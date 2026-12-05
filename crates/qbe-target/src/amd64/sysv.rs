//! AMD64 System V and Apple Mach-O ABI lowering (`amd64/sysv.c`).

use itertools::Itertools;
use qbe_ir::{
    Align, Blk, BlkId, Cls, CompileError, DebugCtx, DebugFlags, FieldKind, Fn, IndexVec, Ins,
    InsBuf, Jmp, JmpKind, LoopInfo, MAX_ALLOC_BYTES, Op, Phi, Ref, SecondaryMap, TmpId, Typ, TypId,
    ValCls, alloc_op_for_align, print_fn,
};

use crate::amd64::reg::{AMD64_SYSV_RSAVE, RAX, RBP, RDX, XMM0, XMM1};

/// Classified AMD64 SysV passing/return representation for a scalar or aggregate operand.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct AClass {
    pub ty_size: u64,
    pub inmem: u8,
    pub align: Align,
    pub size: u64,
    pub cls: [Cls; 2],
    pub refs: [Ref; 2],
}

impl Default for AClass {
    fn default() -> Self {
        Self {
            ty_size: 0,
            inmem: 0,
            align: Align::BYTE,
            size: 0,
            cls: [Cls::Kx, Cls::Kx],
            refs: [Ref::None, Ref::None],
        }
    }
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
struct SysvParams {
    gp_off: u32,
    fp_off: u32,
    sp_off: i64,
}

#[inline]
fn val_cls_or_kl(cls: Cls) -> ValCls {
    ValCls::try_from(cls).unwrap_or(ValCls::Kl)
}

#[inline]
fn align_up_checked(x: u64, al: u64, what: &str, context: &str) -> Result<u64, CompileError> {
    if al <= 1 {
        return Ok(x);
    }
    x.checked_add(al - 1)
        .map(|v| v & !(al - 1))
        .ok_or_else(|| CompileError::InvalidInput {
            context: context.into(),
            message: format!("{what} {x} overflows alignment {al}"),
        })
}

fn blit_size(bytes: u64, context: &str) -> Result<i32, CompileError> {
    i32::try_from(bytes).map_err(|_| CompileError::InvalidInput {
        context: context.into(),
        message: format!("aggregate blit size {bytes} overflows 32-bit signed integer"),
    })
}

#[inline]
fn alloc_size_checked(bytes: u64, context: &str) -> Result<i64, CompileError> {
    if bytes >= MAX_ALLOC_BYTES {
        return Err(CompileError::InvalidInput {
            context: context.into(),
            message: format!("allocation size {bytes} overflows maximum stack allocation"),
        });
    }
    i64::try_from(bytes).map_err(|_| CompileError::InvalidInput {
        context: context.into(),
        message: format!("allocation size {bytes} overflows signed 64-bit integer"),
    })
}

#[inline]
fn stack_offset_i64(bytes: u64, context: &str) -> Result<i64, CompileError> {
    i64::try_from(bytes).map_err(|_| CompileError::InvalidInput {
        context: context.into(),
        message: format!("stack size {bytes} overflows signed 64-bit integer"),
    })
}

/// Decodes return registers and `[int_count, fp_count]` from an AMD64 SysV `Ref::Call` summary.
pub fn amd64_sysv_retregs(call_ref: Ref) -> (u64, [u8; 2]) {
    let val = call_ref.as_call().unwrap_or(0);
    let ni = (val & 3) as u8;
    let nf = ((val >> 2) & 3) as u8;
    let mut mask = 0u64;
    if ni >= 1 {
        mask |= 1u64 << RAX;
    }
    if ni >= 2 {
        mask |= 1u64 << RDX;
    }
    if nf >= 1 {
        mask |= 1u64 << XMM0;
    }
    if nf >= 2 {
        mask |= 1u64 << XMM1;
    }
    (mask, [ni, nf])
}

/// Decodes argument registers and `[int_count, fp_count]` from an AMD64 SysV `Ref::Call` summary.
pub fn amd64_sysv_argregs(call_ref: Ref) -> (u64, [u8; 2]) {
    let val = call_ref.as_call().unwrap_or(0);
    let ni = ((val >> 4) & 15) as u8;
    let nf = ((val >> 8) & 15) as u8;
    let ra = ((val >> 12) & 1) as u8;
    let gp_mask = AMD64_SYSV_RSAVE
        .iter()
        .take(usize::from(ni))
        .fold(0u64, |acc, &r| acc | (1u64 << r));
    let fp_mask = (0..nf).fold(0u64, |acc, j| acc | (1u64 << (XMM0 + j)));
    let ra_mask = if ra != 0 { 1u64 << RAX } else { 0 };
    (gp_mask | fp_mask | ra_mask, [ni + ra, nf])
}

/// Classifies an aggregate type into SysV eightbytes via lazy bounded RLE field iteration.
pub fn typclass(ty: &Typ, types: &IndexVec<TypId, Typ>) -> Result<AClass, CompileError> {
    if ty.align > Align::ALIGN16 {
        return Err(CompileError::InvalidInput {
            context: "amd64_sysv".into(),
            message: "sysv abi requires alignments of 16 or less".into(),
        });
    }

    let al = ty.align.bytes().max(8);
    let sz = align_up_checked(ty.size, al, "aggregate size", "amd64_sysv")?;

    if ty.is_dark || sz > 16 || sz == 0 {
        return Ok(AClass {
            ty_size: ty.size,
            inmem: 1,
            align: ty.align,
            size: sz,
            cls: [Cls::Kx, Cls::Kx],
            refs: [Ref::None, Ref::None],
        });
    }

    let mut cls = [Cls::Kx, Cls::Kx];
    (0..ty.fields.len()).for_each(|arm| {
        ty.iter_flat_fields_up_to(arm, 16, types).for_each(|ff| {
            let eb = (ff.offset / 8) as usize;
            match ff.kind {
                FieldKind::Pad | FieldKind::Typ(_) => {}
                FieldKind::Single | FieldKind::Double => {
                    if cls[eb] == Cls::Kx {
                        cls[eb] = Cls::Kd;
                    }
                }
                FieldKind::Byte | FieldKind::Half | FieldKind::Word | FieldKind::Long => {
                    cls[eb] = Cls::Kl;
                }
            }
        });
    });

    Ok(AClass {
        ty_size: ty.size,
        inmem: 0,
        align: ty.align,
        size: sz,
        cls,
        refs: [Ref::None, Ref::None],
    })
}

fn retr(aret: &AClass) -> ([Ref; 2], u32) {
    const RETREG: [[u8; 2]; 2] = [[RAX, RDX], [XMM0, XMM1]];
    let mut nr = [0usize; 2];
    let mut reg = [Ref::None; 2];
    let mut ca = 0u32;
    let count = aret.size.div_ceil(8).min(2) as usize;
    (0..count).for_each(|n| {
        let k = val_cls_or_kl(aret.cls[n]).kbase();
        reg[n] = Ref::Tmp(TmpId(u32::from(RETREG[k][nr[k]])));
        nr[k] += 1;
        ca += 1u32 << (2 * k);
    });
    (reg, ca)
}

fn rarg(cls: ValCls, ni: &mut usize, ns: &mut usize) -> Ref {
    if cls.kbase() == 0 {
        let reg = AMD64_SYSV_RSAVE[*ni];
        *ni += 1;
        Ref::Tmp(TmpId(u32::from(reg)))
    } else {
        let reg = XMM0 + (*ns as u8);
        *ns += 1;
        Ref::Tmp(TmpId(u32::from(reg)))
    }
}

fn selret(
    bid: BlkId,
    fn_: &mut Fn,
    types: &IndexVec<TypId, Typ>,
    buf: &mut InsBuf,
) -> Result<(), CompileError> {
    let jmp = fn_.blks[bid].jmp;
    if !jmp.kind.is_ret() || jmp.kind == JmpKind::Ret0 {
        return Ok(());
    }

    let r0 = jmp.arg;
    fn_.blks[bid].jmp.kind = JmpKind::Ret0;

    let ca = if jmp.kind == JmpKind::Retc {
        let retty = fn_.retty.ok_or_else(|| CompileError::Internal {
            pass: "amd64_sysv",
            message: "retc in function without return type".into(),
        })?;
        let aret = typclass(&types[retty], types)?;
        if aret.inmem != 0 {
            if fn_.retr.as_tmp().is_none() {
                return Err(CompileError::Internal {
                    pass: "amd64_sysv",
                    message: "missing indirect return pointer temporary".into(),
                });
            }
            let sz = blit_size(aret.ty_size, &fn_.name)?;
            buf.emit(Ins::new(
                Op::Copy,
                ValCls::Kl,
                Ref::Tmp(TmpId(u32::from(RAX))),
                fn_.retr,
                Ref::None,
            ));
            buf.emit(Ins::new(
                Op::Blit1,
                ValCls::Kw,
                Ref::None,
                Ref::Int(sz),
                Ref::None,
            ));
            buf.emit(Ins::new(Op::Blit0, ValCls::Kw, Ref::None, r0, fn_.retr));
            1u32
        } else {
            let (reg, ca) = retr(&aret);
            if aret.size > 8 {
                let r = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
                let c8 = Ref::Con(fn_.get_con(8));
                buf.emit(Ins::new(Op::Load, ValCls::Kl, reg[1], r, Ref::None));
                buf.emit(Ins::new(Op::Add, ValCls::Kl, r, r0, c8));
            }
            buf.emit(Ins::new(Op::Load, ValCls::Kl, reg[0], r0, Ref::None));
            ca
        }
    } else {
        let k = match jmp.kind {
            JmpKind::Retw => ValCls::Kw,
            JmpKind::Retl => ValCls::Kl,
            JmpKind::Rets => ValCls::Ks,
            JmpKind::Retd => ValCls::Kd,
            other => {
                return Err(CompileError::Internal {
                    pass: "amd64_sysv",
                    message: format!("unexpected return kind {other:?} in amd64_sysv"),
                });
            }
        };
        if k.kbase() == 0 {
            buf.emit(Ins::new(
                Op::Copy,
                k,
                Ref::Tmp(TmpId(u32::from(RAX))),
                r0,
                Ref::None,
            ));
            1u32
        } else {
            buf.emit(Ins::new(
                Op::Copy,
                k,
                Ref::Tmp(TmpId(u32::from(XMM0))),
                r0,
                Ref::None,
            ));
            1u32 << 2
        }
    };

    fn_.blks[bid].jmp.arg = Ref::Call(ca);
    Ok(())
}

fn argsclass(
    ins: &[Ins],
    is_par: bool,
    aret: Option<&AClass>,
    types: &IndexVec<TypId, Typ>,
) -> Result<(u32, Vec<AClass>, Ref), CompileError> {
    let mut nint: u32 = if aret.is_some_and(|a| a.inmem != 0) {
        5
    } else {
        6
    };
    let mut nsse: u32 = 8;
    let mut varc: u32 = 0;
    let mut envc: u32 = 0;
    let mut env = Ref::None;

    let classes: Vec<AClass> = ins
        .iter()
        .map(|i| match i.op {
            Op::Arg | Op::Par => {
                let pn = if i.cls.kbase() == 0 {
                    &mut nint
                } else {
                    &mut nsse
                };
                let inmem = if *pn > 0 {
                    *pn -= 1;
                    0
                } else {
                    2
                };
                Ok(AClass {
                    ty_size: 8,
                    inmem,
                    align: Align::ALIGN8,
                    size: 8,
                    cls: [i.cls.as_cls(), Cls::Kx],
                    refs: [Ref::None, Ref::None],
                })
            }
            Op::Argc | Op::Parc => {
                let tid = i.arg[0].as_type().ok_or_else(|| CompileError::Internal {
                    pass: "amd64_sysv",
                    message: "parc/argc missing type operand".into(),
                })?;
                let mut a = typclass(&types[tid], types)?;
                if a.inmem == 0 {
                    let count = a.size.div_ceil(8).min(2) as usize;
                    let (ni, ns) = (0..count).fold((0u32, 0u32), |(ni, ns), idx| {
                        if val_cls_or_kl(a.cls[idx]).kbase() == 0 {
                            (ni + 1, ns)
                        } else {
                            (ni, ns + 1)
                        }
                    });
                    if nint >= ni && nsse >= ns {
                        nint -= ni;
                        nsse -= ns;
                    } else {
                        a.inmem = 1;
                    }
                }
                Ok(a)
            }
            Op::Arge | Op::Pare => {
                envc = 1;
                env = if is_par { i.to } else { i.arg[0] };
                Ok(AClass::default())
            }
            Op::Argv => {
                varc = 1;
                Ok(AClass::default())
            }
            other => Err(CompileError::Internal {
                pass: "amd64_sysv",
                message: format!("unexpected op {other:?} in amd64_sysv argsclass"),
            }),
        })
        .try_collect()?;

    if varc != 0 && envc != 0 {
        return Err(CompileError::InvalidInput {
            context: "amd64_sysv".into(),
            message: "sysv abi does not support variadic env calls".into(),
        });
    }

    let ca = ((varc | envc) << 12) | ((6 - nint) << 4) | ((8 - nsse) << 8);
    Ok((ca, classes, env))
}

fn selcall(
    fn_: &mut Fn,
    types: &IndexVec<TypId, Typ>,
    args: &[Ins],
    call_ins: Ins,
    buf: &mut InsBuf,
    rallocs: &mut Vec<Ins>,
) -> Result<(), CompileError> {
    let aret = call_ins.arg[1]
        .as_type()
        .map(|tid| typclass(&types[tid], types))
        .transpose()?;
    let (mut ca, ac, env) = argsclass(args, false, aret.as_ref(), types)?;

    let stk = ac
        .iter()
        .rev()
        .try_fold(0u64, |mut stk, a| -> Result<u64, CompileError> {
            if a.inmem != 0 {
                if a.align > Align::ALIGN16 {
                    return Err(CompileError::InvalidInput {
                        context: "amd64_sysv".into(),
                        message: "sysv abi requires alignments of 16 or less".into(),
                    });
                }
                stk = stk
                    .checked_add(a.size)
                    .ok_or_else(|| CompileError::InvalidInput {
                        context: "amd64_sysv".into(),
                        message: "call stack argument size overflow".into(),
                    })?;
                if a.align == Align::ALIGN16 {
                    stk = align_up_checked(stk, 16, "stack size", "amd64_sysv")?;
                }
            }
            Ok(stk)
        })?;
    let stk = align_up_checked(stk, 16, "stack size", "amd64_sysv")?;
    let stk_i64 = stack_offset_i64(stk, "amd64_sysv")?;
    if stk != 0 {
        let neg_stk = stk_i64
            .checked_neg()
            .ok_or_else(|| CompileError::InvalidInput {
                context: "amd64_sysv".into(),
                message: format!("call stack frame size {stk} overflows negated offset"),
            })?;
        let r = Ref::Con(fn_.get_con(neg_stk));
        buf.emit(Ins::new(Op::Salloc, ValCls::Kl, Ref::None, r, Ref::None));
    }

    let ret_pad_hidden = if let Some(mut aret) = aret {
        let (r1, hidden) = if aret.inmem != 0 {
            let r1 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
            buf.emit(Ins::new(
                Op::Copy,
                ValCls::Kl,
                call_ins.to,
                Ref::Tmp(TmpId(u32::from(RAX))),
                Ref::None,
            ));
            ca += 1;
            (r1, Some(r1))
        } else {
            if aret.size > 8 {
                let r = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
                let cls1 = val_cls_or_kl(aret.cls[1]);
                aret.refs[1] = Ref::Tmp(fn_.new_tmp(Some("abi"), cls1.as_cls()));
                buf.emit(Ins::new(Op::Storel, ValCls::Kw, Ref::None, aret.refs[1], r));
                let c8 = Ref::Con(fn_.get_con(8));
                buf.emit(Ins::new(Op::Add, ValCls::Kl, r, call_ins.to, c8));
            }
            let cls0 = val_cls_or_kl(aret.cls[0]);
            aret.refs[0] = Ref::Tmp(fn_.new_tmp(Some("abi"), cls0.as_cls()));
            buf.emit(Ins::new(
                Op::Storel,
                ValCls::Kw,
                Ref::None,
                aret.refs[0],
                call_ins.to,
            ));
            let (reg, rca) = retr(&aret);
            ca += rca;
            if aret.size > 8 {
                let cls1 = val_cls_or_kl(aret.cls[1]);
                buf.emit(Ins::new(Op::Copy, cls1, aret.refs[1], reg[1], Ref::None));
            }
            buf.emit(Ins::new(Op::Copy, cls0, aret.refs[0], reg[0], Ref::None));
            (call_ins.to, None)
        };
        let alloc_op = alloc_op_for_align(aret.align)?;
        let alloc_sz = alloc_size_checked(aret.size, "amd64_sysv")?;
        let sz_con = Ref::Con(fn_.get_con(alloc_sz));
        rallocs.push(Ins::new(alloc_op, ValCls::Kl, r1, sz_con, Ref::None));
        hidden
    } else {
        if call_ins.cls.kbase() == 0 {
            buf.emit(Ins::new(
                Op::Copy,
                call_ins.cls,
                call_ins.to,
                Ref::Tmp(TmpId(u32::from(RAX))),
                Ref::None,
            ));
            ca += 1;
        } else {
            buf.emit(Ins::new(
                Op::Copy,
                call_ins.cls,
                call_ins.to,
                Ref::Tmp(TmpId(u32::from(XMM0))),
                Ref::None,
            ));
            ca += 1 << 2;
        }
        None
    };

    buf.emit(Ins::new(
        Op::Call,
        call_ins.cls,
        Ref::None,
        call_ins.arg[0],
        Ref::Call(ca),
    ));

    if env != Ref::None {
        buf.emit(Ins::new(
            Op::Copy,
            ValCls::Kl,
            Ref::Tmp(TmpId(u32::from(RAX))),
            env,
            Ref::None,
        ));
    } else if ((ca >> 12) & 1) != 0 {
        let nfp = Ref::Con(fn_.get_con(i64::from((ca >> 8) & 15)));
        buf.emit(Ins::new(
            Op::Copy,
            ValCls::Kw,
            Ref::Tmp(TmpId(u32::from(RAX))),
            nfp,
            Ref::None,
        ));
    }

    let mut ni = 0usize;
    let mut ns = 0usize;
    if let Some(r1) = ret_pad_hidden {
        let dst = rarg(ValCls::Kl, &mut ni, &mut ns);
        buf.emit(Ins::new(Op::Copy, ValCls::Kl, dst, r1, Ref::None));
    }

    args.iter()
        .zip_eq(&ac)
        .filter(|(i, a)| i.op < Op::Arge && a.inmem == 0)
        .for_each(|(i, a)| {
            let cls0 = val_cls_or_kl(a.cls[0]);
            let r1 = rarg(cls0, &mut ni, &mut ns);
            if i.op == Op::Argc {
                if a.size > 8 {
                    let cls1 = val_cls_or_kl(a.cls[1]);
                    let r2 = rarg(cls1, &mut ni, &mut ns);
                    let r = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
                    let c8 = Ref::Con(fn_.get_con(8));
                    buf.emit(Ins::new(Op::Load, cls1, r2, r, Ref::None));
                    buf.emit(Ins::new(Op::Add, ValCls::Kl, r, i.arg[1], c8));
                }
                buf.emit(Ins::new(Op::Load, cls0, r1, i.arg[1], Ref::None));
            } else {
                buf.emit(Ins::new(Op::Copy, i.cls, r1, i.arg[0], Ref::None));
            }
        });

    if stk == 0 {
        return Ok(());
    }

    let r = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    let mut off = 0u64;
    args.iter()
        .zip_eq(&ac)
        .filter(|(i, a)| i.op < Op::Arge && a.inmem != 0)
        .try_for_each(|(i, a)| -> Result<(), CompileError> {
            let r1 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
            if i.op == Op::Argc {
                if a.align == Align::ALIGN16 {
                    off = align_up_checked(off, 16, "stack offset", "amd64_sysv")?;
                }
                let sz = blit_size(a.ty_size, &fn_.name)?;
                buf.emit(Ins::new(
                    Op::Blit1,
                    ValCls::Kw,
                    Ref::None,
                    Ref::Int(sz),
                    Ref::None,
                ));
                buf.emit(Ins::new(Op::Blit0, ValCls::Kw, Ref::None, i.arg[1], r1));
            } else {
                buf.emit(Ins::new(Op::Storel, ValCls::Kw, Ref::None, i.arg[0], r1));
            }
            let off_i64 = stack_offset_i64(off, "amd64_sysv")?;
            let coff = Ref::Con(fn_.get_con(off_i64));
            buf.emit(Ins::new(Op::Add, ValCls::Kl, r1, r, coff));
            off = off
                .checked_add(a.size)
                .ok_or_else(|| CompileError::InvalidInput {
                    context: "amd64_sysv".into(),
                    message: "stack argument offset overflow".into(),
                })?;
            Ok(())
        })?;
    let cstk = Ref::Con(fn_.get_con(stk_i64));
    buf.emit(Ins::new(Op::Salloc, ValCls::Kl, r, cstk, Ref::None));
    Ok(())
}

fn selpar(
    fn_: &mut Fn,
    types: &IndexVec<TypId, Typ>,
    pars: &[Ins],
) -> Result<(SysvParams, Vec<Ins>), CompileError> {
    let aret = fn_
        .retty
        .map(|tid| typclass(&types[tid], types))
        .transpose()?;
    let (fa, mut ac, env) = argsclass(pars, true, aret.as_ref(), types)?;

    if fn_.vararg && env != Ref::None {
        return Err(CompileError::InvalidInput {
            context: "amd64_sysv".into(),
            message: "sysv abi does not support variadic env functions".into(),
        });
    }

    fn_.reg = amd64_sysv_argregs(Ref::Call(fa)).0;
    let mut buf = InsBuf::with_capacity(pars.len() * 2 + 4);

    pars.iter()
        .zip_eq(&mut ac)
        .filter(|(i, a)| i.op == Op::Parc && a.inmem == 0)
        .try_for_each(|(i, a)| -> Result<(), CompileError> {
            if a.size > 8 {
                let r = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
                let cls1 = val_cls_or_kl(a.cls[1]);
                a.refs[1] = Ref::Tmp(fn_.new_tmp(Some("abi"), cls1.as_cls()));
                buf.emit(Ins::new(Op::Storel, ValCls::Kw, Ref::None, a.refs[1], r));
                let c8 = Ref::Con(fn_.get_con(8));
                buf.emit(Ins::new(Op::Add, ValCls::Kl, r, i.to, c8));
            }
            let cls0 = val_cls_or_kl(a.cls[0]);
            a.refs[0] = Ref::Tmp(fn_.new_tmp(Some("abi"), cls0.as_cls()));
            buf.emit(Ins::new(Op::Storel, ValCls::Kw, Ref::None, a.refs[0], i.to));
            let alloc_op = alloc_op_for_align(a.align)?;
            let alloc_sz = alloc_size_checked(a.size, "amd64_sysv")?;
            let sz_con = Ref::Con(fn_.get_con(alloc_sz));
            buf.emit(Ins::new(alloc_op, ValCls::Kl, i.to, sz_con, Ref::None));
            Ok(())
        })?;

    let mut ni = 0usize;
    let mut ns = 0usize;
    if aret.is_some_and(|a| a.inmem != 0) {
        let r = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
        let src = rarg(ValCls::Kl, &mut ni, &mut ns);
        buf.emit(Ins::new(Op::Copy, ValCls::Kl, r, src, Ref::None));
        fn_.retr = r;
    }

    let mut s = 4i32;
    pars.iter()
        .zip_eq(&ac)
        .try_for_each(|(i, a)| -> Result<(), CompileError> {
            match a.inmem {
                1 => {
                    if a.align > Align::ALIGN16 {
                        return Err(CompileError::InvalidInput {
                            context: "amd64_sysv".into(),
                            message: "sysv abi requires alignments of 16 or less".into(),
                        });
                    }
                    if a.align == Align::ALIGN16 {
                        s = s.checked_add(3).ok_or_else(|| CompileError::InvalidInput {
                            context: "amd64_sysv".into(),
                            message: "parameter stack offset overflow".into(),
                        })? & !3;
                    }
                    if let Some(tid) = i.to.as_tmp() {
                        fn_.tmps[tid].slot = Some(-s);
                    }
                    let delta =
                        i32::try_from(a.size / 4).map_err(|_| CompileError::InvalidInput {
                            context: "amd64_sysv".into(),
                            message: format!(
                                "aggregate parameter size {} overflows stack slot offset",
                                a.size
                            ),
                        })?;
                    s = s
                        .checked_add(delta)
                        .ok_or_else(|| CompileError::InvalidInput {
                            context: "amd64_sysv".into(),
                            message: "parameter stack offset overflow".into(),
                        })?;
                    return Ok(());
                }
                2 => {
                    buf.emit(Ins::new(Op::Load, i.cls, i.to, Ref::Slot(-s), Ref::None));
                    s = s.checked_add(2).ok_or_else(|| CompileError::InvalidInput {
                        context: "amd64_sysv".into(),
                        message: "parameter stack offset overflow".into(),
                    })?;
                    return Ok(());
                }
                _ => {}
            }
            if i.op == Op::Pare {
                return Ok(());
            }
            let cls0 = val_cls_or_kl(a.cls[0]);
            let r = rarg(cls0, &mut ni, &mut ns);
            if i.op == Op::Parc {
                buf.emit(Ins::new(Op::Copy, cls0, a.refs[0], r, Ref::None));
                if a.size > 8 {
                    let cls1 = val_cls_or_kl(a.cls[1]);
                    let r1 = rarg(cls1, &mut ni, &mut ns);
                    buf.emit(Ins::new(Op::Copy, cls1, a.refs[1], r1, Ref::None));
                }
            } else {
                buf.emit(Ins::new(Op::Copy, i.cls, i.to, r, Ref::None));
            }
            Ok(())
        })?;

    if env != Ref::None {
        buf.emit(Ins::new(
            Op::Copy,
            ValCls::Kl,
            env,
            Ref::Tmp(TmpId(u32::from(RAX))),
            Ref::None,
        ));
    }

    let params = SysvParams {
        gp_off: ((fa >> 4) & 15) * 8,
        fp_off: 48 + ((fa >> 8) & 15) * 16,
        sp_off: i64::from(s) * 4,
    };
    Ok((params, buf.finish()))
}

fn split(
    fn_: &mut Fn,
    bid: BlkId,
    buf: &mut InsBuf,
    visits: &mut SecondaryMap<BlkId, u32>,
    loop_info: &mut Option<&mut LoopInfo>,
) -> BlkId {
    let seq = {
        let entry = visits.ensure(bid);
        *entry += 1;
        *entry
    };
    let name = format!("{}.{seq}", fn_.blks[bid].name);
    let mut bn = Blk::new(name);
    bn.ins = std::mem::take(buf).finish();
    let bn_id = fn_.blks.push(bn);
    if let Some(li) = loop_info.as_deref_mut() {
        let w = li.weight.get(bid).copied().unwrap_or(0);
        li.weight.set(bn_id, w);
    }
    if let Some(pos) = fn_.rpo.iter().position(|&id| id == bid) {
        fn_.rpo.insert(pos + 1, bn_id);
    }
    bn_id
}

fn chpred(fn_: &mut Fn, succ: BlkId, old_pred: BlkId, new_pred: BlkId) {
    fn_.blks[succ].phis.iter_mut().for_each(|phi| {
        phi.args.iter_mut().for_each(|(pred, _)| {
            if *pred == old_pred {
                *pred = new_pred;
            }
        });
    });
}

fn selvaarg(
    fn_: &mut Fn,
    bid: BlkId,
    ins: Ins,
    buf: &mut InsBuf,
    visits: &mut SecondaryMap<BlkId, u32>,
    loop_info: &mut Option<&mut LoopInfo>,
) {
    let c4 = Ref::Con(fn_.get_con(4));
    let c8 = Ref::Con(fn_.get_con(8));
    let c16 = Ref::Con(fn_.get_con(16));
    let ap = ins.arg[0];
    let isint = ins.cls.kbase() == 0;

    let loc = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    buf.emit(Ins::new(Op::Load, ins.cls, ins.to, loc, Ref::None));
    let b0 = split(fn_, bid, buf, visits, loop_info);
    let old_jmp = fn_.blks[bid].jmp;
    let old_s1 = fn_.blks[bid].s1;
    let old_s2 = fn_.blks[bid].s2;
    fn_.blks[b0].jmp = old_jmp;
    fn_.blks[b0].s1 = old_s1;
    fn_.blks[b0].s2 = old_s2;
    if let Some(s1) = old_s1 {
        chpred(fn_, s1, bid, b0);
    }
    if let Some(s2) = old_s2
        && old_s2 != old_s1
    {
        chpred(fn_, s2, bid, b0);
    }

    let lreg = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    let nr = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    let r0 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kw));
    let r1 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    buf.emit(Ins::new(Op::Storew, ValCls::Kw, Ref::None, r0, r1));
    buf.emit(Ins::new(
        Op::Add,
        ValCls::Kl,
        r1,
        ap,
        if isint { Ref::CON_Z } else { c4 },
    ));
    buf.emit(Ins::new(
        Op::Add,
        ValCls::Kw,
        r0,
        nr,
        if isint { c8 } else { c16 },
    ));
    let r0 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    let r1 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    buf.emit(Ins::new(Op::Add, ValCls::Kl, lreg, r1, nr));
    buf.emit(Ins::new(Op::Load, ValCls::Kl, r1, r0, Ref::None));
    buf.emit(Ins::new(Op::Add, ValCls::Kl, r0, ap, c16));
    let breg = split(fn_, bid, buf, visits, loop_info);
    fn_.blks[breg].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
    fn_.blks[breg].s1 = Some(b0);

    let lstk = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    let r0 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    let r1 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    buf.emit(Ins::new(Op::Storel, ValCls::Kw, Ref::None, r1, r0));
    buf.emit(Ins::new(Op::Add, ValCls::Kl, r1, lstk, c8));
    buf.emit(Ins::new(Op::Load, ValCls::Kl, lstk, r0, Ref::None));
    buf.emit(Ins::new(Op::Add, ValCls::Kl, r0, ap, c8));
    let bstk = split(fn_, bid, buf, visits, loop_info);
    fn_.blks[bstk].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
    fn_.blks[bstk].s1 = Some(b0);

    fn_.blks[b0].phis.push(Phi {
        to: loc,
        cls: ValCls::Kl,
        args: vec![(bstk, lstk), (breg, lreg)],
    });

    let r0 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    let r1 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kw));
    fn_.blks[bid].jmp = Jmp::new(JmpKind::Jnz, r1);
    fn_.blks[bid].s1 = Some(breg);
    fn_.blks[bid].s2 = Some(bstk);
    let c = Ref::Con(fn_.get_con(if isint { 48 } else { 176 }));
    buf.emit(Ins::new(Op::Cultw, ValCls::Kw, r1, nr, c));
    buf.emit(Ins::new(Op::Loadsw, ValCls::Kl, nr, r0, Ref::None));
    buf.emit(Ins::new(
        Op::Add,
        ValCls::Kl,
        r0,
        ap,
        if isint { Ref::CON_Z } else { c4 },
    ));
}

fn selvastart(fn_: &mut Fn, params: SysvParams, ap: Ref, buf: &mut InsBuf) {
    let r0 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    let r1 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    let c_m176 = Ref::Con(fn_.get_con(-176));
    let c16 = Ref::Con(fn_.get_con(16));
    buf.emit(Ins::new(Op::Storel, ValCls::Kw, Ref::None, r1, r0));
    buf.emit(Ins::new(
        Op::Add,
        ValCls::Kl,
        r1,
        Ref::Tmp(TmpId(u32::from(RBP))),
        c_m176,
    ));
    buf.emit(Ins::new(Op::Add, ValCls::Kl, r0, ap, c16));

    let r0 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    let r1 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    let c_sp = Ref::Con(fn_.get_con(params.sp_off));
    let c8 = Ref::Con(fn_.get_con(8));
    buf.emit(Ins::new(Op::Storel, ValCls::Kw, Ref::None, r1, r0));
    buf.emit(Ins::new(
        Op::Add,
        ValCls::Kl,
        r1,
        Ref::Tmp(TmpId(u32::from(RBP))),
        c_sp,
    ));
    buf.emit(Ins::new(Op::Add, ValCls::Kl, r0, ap, c8));

    let r0 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    let c_fp = Ref::Con(fn_.get_con(i64::from(params.fp_off)));
    let c4 = Ref::Con(fn_.get_con(4));
    let c_gp = Ref::Con(fn_.get_con(i64::from(params.gp_off)));
    buf.emit(Ins::new(Op::Storew, ValCls::Kw, Ref::None, c_fp, r0));
    buf.emit(Ins::new(Op::Add, ValCls::Kl, r0, ap, c4));
    buf.emit(Ins::new(Op::Storew, ValCls::Kw, Ref::None, c_gp, ap));
}

/// Lowers AMD64 SysV/Apple parameters, calls, returns, and variadics (`amd64/sysv.c:amd64_sysv_abi`).
pub fn abi1(
    fn_: &mut Fn,
    types: &IndexVec<TypId, Typ>,
    mut loop_info: Option<&mut LoopInfo>,
    dbg: Option<&mut DebugCtx<'_>>,
) -> Result<(), CompileError> {
    if fn_.blks.is_empty() {
        return Ok(());
    }

    let start = fn_.start;
    let par_end = fn_.blks[start]
        .ins
        .iter()
        .position(|i| !i.op.is_par())
        .unwrap_or(fn_.blks[start].ins.len());
    let pars = fn_.blks[start].ins[..par_end].to_vec();
    let (params, lowered_pars) = selpar(fn_, types, &pars)?;
    let rest = fn_.blks[start].ins.split_off(par_end);
    fn_.blks[start].ins = lowered_pars;
    fn_.blks[start].ins.extend(rest);

    let blocks: Vec<BlkId> = if fn_.rpo.is_empty() {
        fn_.blks.indices().collect()
    } else {
        fn_.rpo.clone()
    };
    let ordered: Vec<BlkId> = blocks
        .into_iter()
        .filter(|&bid| bid != start)
        .chain(std::iter::once(start))
        .collect();

    let mut visits = SecondaryMap::with_len(fn_.blks.len(), 0u32);
    let mut rallocs = Vec::new();

    ordered
        .into_iter()
        .try_for_each(|bid| -> Result<(), CompileError> {
            let mut buf = InsBuf::with_capacity(fn_.blks[bid].ins.len() + 8);
            selret(bid, fn_, types, &mut buf)?;
            let old_ins = std::mem::take(&mut fn_.blks[bid].ins);
            let mut idx = old_ins.len();

            std::iter::from_fn(|| {
                if idx == 0 {
                    return None;
                }
                idx -= 1;
                let ins = old_ins[idx];
                let res = match ins.op {
                    Op::Call => {
                        let arg_start = old_ins[..idx]
                            .iter()
                            .rposition(|x| !x.op.is_arg())
                            .map_or(0, |p| p + 1);
                        let r = selcall(
                            fn_,
                            types,
                            &old_ins[arg_start..idx],
                            ins,
                            &mut buf,
                            &mut rallocs,
                        );
                        idx = arg_start;
                        r
                    }
                    Op::Vastart => {
                        selvastart(fn_, params, ins.arg[0], &mut buf);
                        Ok(())
                    }
                    Op::Vaarg => {
                        selvaarg(fn_, bid, ins, &mut buf, &mut visits, &mut loop_info);
                        Ok(())
                    }
                    op if op.is_arg() => Err(CompileError::Internal {
                        pass: "amd64_sysv",
                        message: format!("stray {op:?} without call"),
                    }),
                    _ => {
                        buf.emit(ins);
                        Ok(())
                    }
                };
                Some(res)
            })
            .try_for_each(|r| r)?;

            if bid == start {
                rallocs.iter().rev().copied().for_each(|ins| buf.emit(ins));
            }
            fn_.blks[bid].ins = buf.finish();
            Ok(())
        })?;

    if let Some(ctx) = dbg
        && ctx.is_enabled(DebugFlags::A)
    {
        writeln!(ctx.out, "\n> After ABI lowering:")?;
        print_fn(fn_, ctx.interner, ctx.out)?;
    }

    Ok(())
}
