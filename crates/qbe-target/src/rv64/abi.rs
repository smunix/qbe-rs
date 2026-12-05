//! RV64 LP64D ABI lowering (`rv64/abi.c`).

use itertools::Itertools;
use qbe_ir::{
    Align, BlkId, Cls, CompileError, DebugCtx, DebugFlags, FieldKind, Fn, IndexVec, Ins, InsBuf,
    JmpKind, LoopInfo, Op, Ref, TmpId, Typ, TypId, ValCls, alloc_op_for_align, print_fn,
};

use crate::rv64::reg::{
    A0, A1, A2, A3, A4, A5, A6, A7, FA0, FA1, FA2, FA3, FA4, FA5, FA6, FA7, T5,
};

pub const CPTR: u8 = 1;
pub const CSTK1: u8 = 2;
pub const CSTK2: u8 = 4;
pub const CSTK: u8 = CSTK1 | CSTK2;
pub const CFPINT: u8 = 8;

const GPREG: [u8; 8] = [A0, A1, A2, A3, A4, A5, A6, A7];
const FPREG: [u8; 8] = [FA0, FA1, FA2, FA3, FA4, FA5, FA6, FA7];

/// Classified LP64D passing/return representation for a scalar or aggregate operand.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct Class {
    pub class: u8,
    pub ty_size: u64,
    pub ty_align: Align,
    pub reg: [u8; 2],
    pub cls: [ValCls; 2],
    pub off: [u64; 2],
    pub ngp: u8,
    pub nfp: u8,
    pub nreg: u8,
}

impl Default for Class {
    fn default() -> Self {
        Self {
            class: 0,
            ty_size: 0,
            ty_align: Align::BYTE,
            reg: [0; 2],
            cls: [ValCls::Kw; 2],
            off: [0; 2],
            ngp: 0,
            nfp: 0,
            nreg: 0,
        }
    }
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
struct Params {
    ngp: u8,
    nfp: u8,
    stk: i32,
}

#[inline]
const fn store_op(cls: ValCls) -> Op {
    match cls {
        ValCls::Kw => Op::Storew,
        ValCls::Kl => Op::Storel,
        ValCls::Ks => Op::Stores,
        ValCls::Kd => Op::Stored,
    }
}

fn blit_size(bytes: u64, context: &str) -> Result<i32, CompileError> {
    i32::try_from(bytes).map_err(|_| CompileError::InvalidInput {
        context: context.into(),
        message: format!("aggregate blit size {bytes} overflows 32-bit signed integer"),
    })
}

/// Decodes return registers and `[int_count, fp_count]` from an RV64 `Ref::Call` summary.
pub fn rv64_retregs(call_ref: Ref) -> (u64, [u8; 2]) {
    let val = call_ref.as_call().unwrap_or(0);
    let ngp = (val & 3) as u8;
    let nfp = ((val >> 2) & 3) as u8;
    let gp_mask = (0..ngp).fold(0u64, |acc, i| acc | (1u64 << (A0 + i)));
    let fp_mask = (0..nfp).fold(0u64, |acc, i| acc | (1u64 << (FA0 + i)));
    (gp_mask | fp_mask, [ngp, nfp])
}

/// Decodes argument registers and `[int_count, fp_count]` from an RV64 `Ref::Call` summary.
pub fn rv64_argregs(call_ref: Ref) -> (u64, [u8; 2]) {
    let val = call_ref.as_call().unwrap_or(0);
    let ngp = ((val >> 4) & 15) as u8;
    let nfp = ((val >> 8) & 15) as u8;
    let t5 = ((val >> 12) & 1) as u8;
    let gp_mask = (0..ngp).fold(0u64, |acc, i| acc | (1u64 << (A0 + i)));
    let fp_mask = (0..nfp).fold(0u64, |acc, i| acc | (1u64 << (FA0 + i)));
    (gp_mask | fp_mask | (u64::from(t5) << T5), [ngp + t5, nfp])
}

fn disqualifies_fpstruct(ty: &Typ, types: &IndexVec<TypId, Typ>) -> bool {
    if ty.is_union || ty.is_dark {
        return true;
    }
    ty.fields.first().is_some_and(|arm| {
        arm.iter().any(|field| match field.kind {
            FieldKind::Typ(tid) => disqualifies_fpstruct(&types[tid], types),
            _ => false,
        })
    })
}

fn fpstruct(ty: &Typ, types: &IndexVec<TypId, Typ>, c: &mut Class) -> bool {
    if disqualifies_fpstruct(ty, types) {
        return false;
    }
    let ok = ty
        .iter_flat_fields_up_to(0, 16, types)
        .try_for_each(|field| {
            if field.kind == FieldKind::Pad {
                return Ok(());
            }
            let n = usize::from(c.nfp + c.ngp);
            if n == 2 {
                return Err(());
            }
            match field.kind {
                FieldKind::Byte | FieldKind::Half | FieldKind::Word => {
                    c.cls[n] = ValCls::Kw;
                    c.ngp += 1;
                }
                FieldKind::Long => {
                    c.cls[n] = ValCls::Kl;
                    c.ngp += 1;
                }
                FieldKind::Single => {
                    c.cls[n] = ValCls::Ks;
                    c.nfp += 1;
                }
                FieldKind::Double => {
                    c.cls[n] = ValCls::Kd;
                    c.nfp += 1;
                }
                FieldKind::Pad | FieldKind::Typ(_) => return Err(()),
            }
            c.off[n] = field.offset;
            Ok(())
        })
        .is_ok();
    ok && c.nfp > 0
}

/// Classifies an aggregate type under the RISC-V LP64D ABI.
pub fn typclass(
    ty: &Typ,
    types: &IndexVec<TypId, Typ>,
    fpabi: bool,
    gp_start: usize,
    fp_start: usize,
) -> Result<Class, CompileError> {
    if ty.align > Align::ALIGN16 {
        return Err(CompileError::InvalidInput {
            context: "rv64_abi".into(),
            message: "alignments larger than 16 are not supported".into(),
        });
    }

    let mut c = Class {
        ty_size: ty.size,
        ty_align: ty.align,
        ..Class::default()
    };

    if ty.is_dark || ty.size > 16 || ty.size == 0 {
        c.class |= CPTR;
        c.cls[0] = ValCls::Kl;
        c.off[0] = 0;
        c.ngp = 1;
    } else if !fpabi || !fpstruct(ty, types, &mut c) {
        c.nfp = 0;
        c.cls = [ValCls::Kw; 2];
        c.off = [0; 2];
        let n = ty.size.div_ceil(8) as usize;
        (0..n).for_each(|i| {
            c.cls[i] = ValCls::Kl;
            c.off[i] = (8 * i) as u64;
        });
        c.ngp = n as u8;
    }

    c.nreg = c.nfp + c.ngp;
    let mut gp_idx = gp_start;
    let mut fp_idx = fp_start;
    (0..usize::from(c.nreg)).for_each(|i| {
        if c.cls[i].kbase() == 0 {
            c.reg[i] = GPREG.get(gp_idx).copied().unwrap_or(0);
            gp_idx += 1;
        } else {
            c.reg[i] = FPREG.get(fp_idx).copied().unwrap_or(0);
            fp_idx += 1;
        }
    });

    Ok(c)
}

fn sttmps(c: &Class, ntmp: usize, mem: Ref, fn_: &mut Fn, buf: &mut InsBuf) -> Vec<Ref> {
    (0..ntmp)
        .map(|i| {
            let tmp = Ref::Tmp(fn_.new_tmp(Some("abi"), c.cls[i].as_cls()));
            let addr = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
            let coff = Ref::Con(fn_.get_con(c.off[i] as i64));
            buf.emit(Ins::new(
                store_op(c.cls[i]),
                ValCls::Kw,
                Ref::None,
                tmp,
                addr,
            ));
            buf.emit(Ins::new(Op::Add, ValCls::Kl, addr, mem, coff));
            tmp
        })
        .collect()
}

fn ldregs(c: &Class, mem: Ref, fn_: &mut Fn, buf: &mut InsBuf) {
    (0..usize::from(c.nreg)).for_each(|i| {
        let addr = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
        let coff = Ref::Con(fn_.get_con(c.off[i] as i64));
        buf.emit(Ins::new(
            Op::Load,
            c.cls[i],
            Ref::Tmp(TmpId(u32::from(c.reg[i]))),
            addr,
            Ref::None,
        ));
        buf.emit(Ins::new(Op::Add, ValCls::Kl, addr, mem, coff));
    });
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

    let r = jmp.arg;
    fn_.blks[bid].jmp.kind = JmpKind::Ret0;

    let cty = if jmp.kind == JmpKind::Retc {
        let retty = fn_.retty.ok_or_else(|| CompileError::Internal {
            pass: "rv64_abi",
            message: "retc in function without return type".into(),
        })?;
        let cr = typclass(&types[retty], types, true, 0, 0)?;
        if (cr.class & CPTR) != 0 {
            if fn_.retr.as_tmp().is_none() {
                return Err(CompileError::Internal {
                    pass: "rv64_abi",
                    message: "missing indirect return pointer temporary".into(),
                });
            }
            let sz = blit_size(cr.ty_size, &fn_.name)?;
            buf.emit(Ins::new(
                Op::Blit1,
                ValCls::Kw,
                Ref::None,
                Ref::Int(sz),
                Ref::None,
            ));
            buf.emit(Ins::new(Op::Blit0, ValCls::Kw, Ref::None, r, fn_.retr));
            0u32
        } else {
            ldregs(&cr, r, fn_, buf);
            (u32::from(cr.nfp) << 2) | u32::from(cr.ngp)
        }
    } else {
        let k = match jmp.kind {
            JmpKind::Retw => ValCls::Kw,
            JmpKind::Retl => ValCls::Kl,
            JmpKind::Rets => ValCls::Ks,
            JmpKind::Retd => ValCls::Kd,
            other => {
                return Err(CompileError::Internal {
                    pass: "rv64_abi",
                    message: format!("unexpected return kind {other:?} in rv64_abi"),
                });
            }
        };
        if k.kbase() == 0 {
            buf.emit(Ins::new(
                Op::Copy,
                k,
                Ref::Tmp(TmpId(u32::from(A0))),
                r,
                Ref::None,
            ));
            1u32
        } else {
            buf.emit(Ins::new(
                Op::Copy,
                k,
                Ref::Tmp(TmpId(u32::from(FA0))),
                r,
                Ref::None,
            ));
            1u32 << 2
        }
    };

    fn_.blks[bid].jmp.arg = Ref::Call(cty);
    Ok(())
}

/// Classifies parameter or argument instructions under LP64D, returning `(rcall_bits, classes)`.
pub fn argsclass(
    ins: &[Ins],
    types: &IndexVec<TypId, Typ>,
    retptr: bool,
) -> Result<(u32, Vec<Class>), CompileError> {
    let mut gp_idx = 0usize;
    let mut fp_idx = 0usize;
    let mut ngp = 8u8;
    let mut nfp = 8u8;
    let mut vararg = false;
    let mut envc = 0u32;

    if retptr {
        gp_idx += 1;
        ngp -= 1;
    }

    let classes: Vec<Class> = ins
        .iter()
        .map(|i| {
            let mut c = Class::default();
            match i.op {
                Op::Par | Op::Arg => {
                    c.cls[0] = i.cls;
                    if !vararg && i.cls.kbase() == 1 && nfp > 0 {
                        nfp -= 1;
                        c.reg[0] = FPREG[fp_idx];
                        fp_idx += 1;
                    } else if ngp > 0 {
                        if i.cls.kbase() == 1 {
                            c.class |= CFPINT;
                        }
                        ngp -= 1;
                        c.reg[0] = GPREG[gp_idx];
                        gp_idx += 1;
                    } else {
                        c.class |= CSTK1;
                    }
                }
                Op::Argv => {
                    vararg = true;
                }
                Op::Parc | Op::Argc => {
                    let tid = i.arg[0].as_type().ok_or_else(|| CompileError::Internal {
                        pass: "rv64_abi",
                        message: "parc/argc missing type operand".into(),
                    })?;
                    c = typclass(&types[tid], types, !vararg, gp_idx, fp_idx)?;
                    // Strict `>` preserves LP64D FP-struct passing when remaining registers match exactly.
                    if c.nfp > 0 && (c.nfp > nfp || c.ngp > ngp) {
                        c = typclass(&types[tid], types, false, gp_idx, fp_idx)?;
                    }
                    if c.ngp <= ngp {
                        ngp -= c.ngp;
                        nfp -= c.nfp;
                        gp_idx += usize::from(c.ngp);
                        fp_idx += usize::from(c.nfp);
                    } else if ngp > 0 {
                        c.class |= CSTK2;
                        c.nreg = 1;
                        ngp -= 1;
                        gp_idx += 1;
                    } else {
                        c.class |= CSTK1;
                        if c.nreg > 1 {
                            c.class |= CSTK2;
                        }
                        c.nreg = 0;
                    }
                }
                Op::Pare | Op::Arge => {
                    c.reg[0] = T5;
                    c.cls[0] = ValCls::Kl;
                    envc = 1;
                }
                other => {
                    return Err(CompileError::Internal {
                        pass: "rv64_abi",
                        message: format!("unexpected op {other:?} in rv64 argsclass"),
                    });
                }
            }
            Ok(c)
        })
        .try_collect()?;

    if envc != 0 && vararg {
        return Err(CompileError::InvalidInput {
            context: "rv64_abi".into(),
            message: "can't use env with varargs".into(),
        });
    }

    let cty = (envc << 12) | ((gp_idx as u32) << 4) | ((fp_idx as u32) << 8);
    Ok((cty, classes))
}

fn stkblob(r: Ref, c: &Class, fn_: &mut Fn, il: &mut Vec<Ins>) -> Result<(), CompileError> {
    let op = alloc_op_for_align(c.ty_align)?;
    let rounded = c
        .ty_size
        .checked_add(7)
        .ok_or_else(|| CompileError::InvalidInput {
            context: fn_.name.clone(),
            message: "aggregate stack allocation size overflow".into(),
        })?
        & !7;
    let sz_i64 = i64::try_from(rounded).map_err(|_| CompileError::InvalidInput {
        context: fn_.name.clone(),
        message: "aggregate stack allocation size overflow".into(),
    })?;
    let csz = Ref::Con(fn_.get_con(sz_i64));
    il.push(Ins::new(op, ValCls::Kl, r, csz, Ref::None));
    Ok(())
}

fn selcall(
    fn_: &mut Fn,
    types: &IndexVec<TypId, Typ>,
    raw_args: &[Ins],
    call_ins: Ins,
    buf: &mut InsBuf,
    il: &mut Vec<Ins>,
) -> Result<(), CompileError> {
    let mut args = raw_args.to_vec();
    let cr = if let Some(retty) = call_ins.arg[1].as_type() {
        typclass(&types[retty], types, true, 0, 0)?
    } else {
        Class::default()
    };

    let (mut cty, ca) = argsclass(&args, types, (cr.class & CPTR) != 0)?;

    let mut stk = 0u64;
    args.iter_mut()
        .zip_eq(&ca)
        .try_for_each(|(arg, c)| -> Result<(), CompileError> {
            if arg.op == Op::Argv {
                return Ok(());
            }
            if (c.class & CPTR) != 0 {
                let tmp = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
                arg.arg[0] = tmp;
                stkblob(tmp, c, fn_, il)?;
                arg.op = Op::Arg;
            }
            if (c.class & CSTK1) != 0 {
                stk = stk
                    .checked_add(8)
                    .ok_or_else(|| CompileError::InvalidInput {
                        context: fn_.name.clone(),
                        message: "call argument stack size overflow".into(),
                    })?;
            }
            if (c.class & CSTK2) != 0 {
                stk = stk
                    .checked_add(8)
                    .ok_or_else(|| CompileError::InvalidInput {
                        context: fn_.name.clone(),
                        message: "call argument stack size overflow".into(),
                    })?;
            }
            Ok(())
        })?;

    stk = stk
        .checked_add(stk & 15)
        .ok_or_else(|| CompileError::InvalidInput {
            context: fn_.name.clone(),
            message: "call argument stack alignment overflow".into(),
        })?;
    if stk != 0 {
        let neg_stk = i64::try_from(stk)
            .ok()
            .and_then(i64::checked_neg)
            .ok_or_else(|| CompileError::InvalidInput {
                context: fn_.name.clone(),
                message: "call argument stack size overflow".into(),
            })?;
        let c_neg = Ref::Con(fn_.get_con(neg_stk));
        buf.emit(Ins::new(
            Op::Salloc,
            ValCls::Kl,
            Ref::None,
            c_neg,
            Ref::None,
        ));
    }

    if call_ins.arg[1].as_type().is_some() {
        stkblob(call_ins.to, &cr, fn_, il)?;
        cty |= (u32::from(cr.nfp) << 2) | u32::from(cr.ngp);
        if (cr.class & CPTR) != 0 {
            // `spill::dopm` expects calls returning via hidden pointer to be followed by a register copy.
            buf.emit(Ins::new(
                Op::Copy,
                ValCls::Kw,
                Ref::None,
                Ref::Tmp(TmpId(u32::from(A0))),
                Ref::None,
            ));
        } else {
            let n = usize::from(cr.nreg);
            let tmps = sttmps(&cr, n, call_ins.to, fn_, buf);
            (0..n).for_each(|j| {
                buf.emit(Ins::new(
                    Op::Copy,
                    cr.cls[j],
                    tmps[j],
                    Ref::Tmp(TmpId(u32::from(cr.reg[j]))),
                    Ref::None,
                ));
            });
        }
    } else if call_ins.cls.kbase() == 0 {
        buf.emit(Ins::new(
            Op::Copy,
            call_ins.cls,
            call_ins.to,
            Ref::Tmp(TmpId(u32::from(A0))),
            Ref::None,
        ));
        cty |= 1;
    } else {
        buf.emit(Ins::new(
            Op::Copy,
            call_ins.cls,
            call_ins.to,
            Ref::Tmp(TmpId(u32::from(FA0))),
            Ref::None,
        ));
        cty |= 1 << 2;
    }

    buf.emit(Ins::new(
        Op::Call,
        ValCls::Kw,
        Ref::None,
        call_ins.arg[0],
        Ref::Call(cty),
    ));

    if (cr.class & CPTR) != 0 {
        buf.emit(Ins::new(
            Op::Copy,
            ValCls::Kl,
            Ref::Tmp(TmpId(u32::from(A0))),
            call_ins.to,
            Ref::None,
        ));
    }

    let fpint_tmps: Vec<Option<(ValCls, Ref)>> = args
        .iter()
        .zip_eq(&ca)
        .map(|(arg, c)| {
            if arg.op == Op::Argv || (c.class & CSTK1) != 0 {
                return None;
            }
            if arg.op == Op::Argc {
                ldregs(c, arg.arg[1], fn_, buf);
                None
            } else if (c.class & CFPINT) != 0 {
                let k = if c.cls[0].is_wide() {
                    ValCls::Kl
                } else {
                    ValCls::Kw
                };
                let r = Ref::Tmp(fn_.new_tmp(Some("abi"), k.as_cls()));
                buf.emit(Ins::new(
                    Op::Copy,
                    k,
                    Ref::Tmp(TmpId(u32::from(c.reg[0]))),
                    r,
                    Ref::None,
                ));
                Some((k, r))
            } else {
                buf.emit(Ins::new(
                    Op::Copy,
                    c.cls[0],
                    Ref::Tmp(TmpId(u32::from(c.reg[0]))),
                    arg.arg[0],
                    Ref::None,
                ));
                None
            }
        })
        .collect();

    args.iter().zip_eq(&ca).zip_eq(&fpint_tmps).try_for_each(
        |((arg, c), fpint)| -> Result<(), CompileError> {
            if let Some((k, r)) = *fpint {
                buf.emit(Ins::new(Op::Cast, k, r, arg.arg[0], Ref::None));
            }
            if (c.class & CPTR) != 0 {
                let sz = blit_size(c.ty_size, &fn_.name)?;
                buf.emit(Ins::new(
                    Op::Blit1,
                    ValCls::Kw,
                    Ref::None,
                    Ref::Int(sz),
                    Ref::None,
                ));
                buf.emit(Ins::new(
                    Op::Blit0,
                    ValCls::Kw,
                    Ref::None,
                    arg.arg[1],
                    arg.arg[0],
                ));
            }
            Ok(())
        },
    )?;

    if stk == 0 {
        return Ok(());
    }

    let r = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    let mut off = 0u64;
    args.iter()
        .zip_eq(&ca)
        .filter(|(arg, c)| arg.op != Op::Argv && (c.class & CSTK) != 0)
        .try_for_each(|(arg, c)| -> Result<(), CompileError> {
            if arg.op == Op::Arg {
                let r1 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
                if arg.cls == ValCls::Kw {
                    let ext = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
                    buf.emit(Ins::new(Op::Storel, ValCls::Kw, Ref::None, ext, r1));
                    buf.emit(Ins::new(Op::Extsw, ValCls::Kl, ext, arg.arg[0], Ref::None));
                } else {
                    buf.emit(Ins::new(
                        store_op(arg.cls),
                        ValCls::Kw,
                        Ref::None,
                        arg.arg[0],
                        r1,
                    ));
                }
                let coff = Ref::Con(fn_.get_con(off as i64));
                buf.emit(Ins::new(Op::Add, ValCls::Kl, r1, r, coff));
                off = off
                    .checked_add(8)
                    .ok_or_else(|| CompileError::InvalidInput {
                        context: fn_.name.clone(),
                        message: "call argument stack offset overflow".into(),
                    })?;
            } else if arg.op == Op::Argc {
                if (c.class & CSTK1) != 0 {
                    let r1 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
                    let r2 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
                    let coff = Ref::Con(fn_.get_con(off as i64));
                    buf.emit(Ins::new(Op::Storel, ValCls::Kw, Ref::None, r2, r1));
                    buf.emit(Ins::new(Op::Add, ValCls::Kl, r1, r, coff));
                    buf.emit(Ins::new(Op::Load, ValCls::Kl, r2, arg.arg[1], Ref::None));
                    off = off
                        .checked_add(8)
                        .ok_or_else(|| CompileError::InvalidInput {
                            context: fn_.name.clone(),
                            message: "call argument stack offset overflow".into(),
                        })?;
                }
                if (c.class & CSTK2) != 0 {
                    let r1 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
                    let r2 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
                    let r3 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
                    let coff = Ref::Con(fn_.get_con(off as i64));
                    let c8 = Ref::Con(fn_.get_con(8));
                    buf.emit(Ins::new(Op::Storel, ValCls::Kw, Ref::None, r2, r1));
                    buf.emit(Ins::new(Op::Add, ValCls::Kl, r1, r, coff));
                    buf.emit(Ins::new(Op::Load, ValCls::Kl, r2, r3, Ref::None));
                    buf.emit(Ins::new(Op::Add, ValCls::Kl, r3, arg.arg[1], c8));
                    off = off
                        .checked_add(8)
                        .ok_or_else(|| CompileError::InvalidInput {
                            context: fn_.name.clone(),
                            message: "call argument stack offset overflow".into(),
                        })?;
                }
            }
            Ok(())
        })?;

    let c_stk = Ref::Con(fn_.get_con(stk as i64));
    buf.emit(Ins::new(Op::Salloc, ValCls::Kl, r, c_stk, Ref::None));
    Ok(())
}

fn selpar(
    fn_: &mut Fn,
    types: &IndexVec<TypId, Typ>,
    raw_pars: &[Ins],
) -> Result<(Params, Vec<Ins>), CompileError> {
    let mut pars = raw_pars.to_vec();
    let mut buf = InsBuf::with_capacity(pars.len() * 2 + 4);

    let cr_is_ptr = if let Some(retty) = fn_.retty {
        let cr = typclass(&types[retty], types, true, 0, 0)?;
        if (cr.class & CPTR) != 0 {
            let retr = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
            fn_.retr = retr;
            buf.emit(Ins::new(
                Op::Copy,
                ValCls::Kl,
                retr,
                Ref::Tmp(TmpId(u32::from(A0))),
                Ref::None,
            ));
            true
        } else {
            false
        }
    } else {
        false
    };

    let (cty, mut ca) = argsclass(&pars, types, cr_is_ptr)?;
    if fn_.vararg && ((cty >> 12) & 1) != 0 {
        return Err(CompileError::InvalidInput {
            context: "rv64_abi".into(),
            message: "can't use env with varargs".into(),
        });
    }
    fn_.reg = rv64_argregs(Ref::Call(cty)).0;

    let mut il = Vec::new();
    let mut tmps = Vec::new();
    pars.iter_mut()
        .zip_eq(&mut ca)
        .try_for_each(|(p, c)| -> Result<(), CompileError> {
            if (c.class & CFPINT) != 0 {
                let dst = p.to;
                let fp_cls = c.cls[0];
                let int_cls = if fp_cls.is_wide() {
                    ValCls::Kl
                } else {
                    ValCls::Kw
                };
                c.cls[0] = int_cls;
                p.to = Ref::Tmp(fn_.new_tmp(Some("abi"), int_cls.as_cls()));
                buf.emit(Ins::new(Op::Cast, fp_cls, dst, p.to, Ref::None));
            }
            if p.op == Op::Parc && (c.class & CPTR) == 0 && c.nreg != 0 {
                let mut nt = usize::from(c.nreg);
                if (c.class & CSTK2) != 0 {
                    c.cls[1] = ValCls::Kl;
                    c.off[1] = 8;
                    nt = 2;
                }
                tmps.extend(sttmps(c, nt, p.to, fn_, &mut buf));
                stkblob(p.to, c, fn_, &mut il)?;
            }
            Ok(())
        })?;

    il.into_iter().rev().for_each(|ins| buf.emit(ins));

    let mut tmp_iter = tmps.into_iter();
    let mut s = 2i32 + 8 * i32::from(fn_.vararg);
    pars.iter()
        .zip_eq(&ca)
        .try_for_each(|(p, c)| -> Result<(), CompileError> {
            if p.op == Op::Parc && (c.class & CPTR) == 0 {
                if c.nreg == 0 {
                    if let Some(tid) = p.to.as_tmp() {
                        fn_.tmps[tid].slot = Some(-s);
                    }
                    let delta = if (c.class & CSTK2) != 0 { 2 } else { 1 };
                    s = s
                        .checked_add(delta)
                        .ok_or_else(|| CompileError::InvalidInput {
                            context: fn_.name.clone(),
                            message: "parameter stack slot overflow".into(),
                        })?;
                    return Ok(());
                }
                (0..usize::from(c.nreg)).try_for_each(|j| -> Result<(), CompileError> {
                    let dst = tmp_iter.next().ok_or_else(|| CompileError::Internal {
                        pass: "rv64_abi",
                        message: "missing parameter temporary".into(),
                    })?;
                    buf.emit(Ins::new(
                        Op::Copy,
                        c.cls[j],
                        dst,
                        Ref::Tmp(TmpId(u32::from(c.reg[j]))),
                        Ref::None,
                    ));
                    Ok(())
                })?;
                if (c.class & CSTK2) != 0 {
                    let dst = tmp_iter.next().ok_or_else(|| CompileError::Internal {
                        pass: "rv64_abi",
                        message: "missing straddling parameter temporary".into(),
                    })?;
                    buf.emit(Ins::new(
                        Op::Load,
                        ValCls::Kl,
                        dst,
                        Ref::Slot(-s),
                        Ref::None,
                    ));
                    s = s.checked_add(1).ok_or_else(|| CompileError::InvalidInput {
                        context: fn_.name.clone(),
                        message: "parameter stack slot overflow".into(),
                    })?;
                }
            } else if (c.class & CSTK1) != 0 {
                buf.emit(Ins::new(Op::Load, c.cls[0], p.to, Ref::Slot(-s), Ref::None));
                s = s.checked_add(1).ok_or_else(|| CompileError::InvalidInput {
                    context: fn_.name.clone(),
                    message: "parameter stack slot overflow".into(),
                })?;
            } else {
                buf.emit(Ins::new(
                    Op::Copy,
                    c.cls[0],
                    p.to,
                    Ref::Tmp(TmpId(u32::from(c.reg[0]))),
                    Ref::None,
                ));
            }
            Ok(())
        })?;

    let params = Params {
        stk: s,
        ngp: ((cty >> 4) & 15) as u8,
        nfp: ((cty >> 8) & 15) as u8,
    };
    Ok((params, buf.finish()))
}

fn selvaarg(fn_: &mut Fn, ins: Ins, buf: &mut InsBuf) {
    let loc = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    let newloc = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    let c8 = Ref::Con(fn_.get_con(8));
    buf.emit(Ins::new(
        Op::Storel,
        ValCls::Kw,
        Ref::None,
        newloc,
        ins.arg[0],
    ));
    buf.emit(Ins::new(Op::Add, ValCls::Kl, newloc, loc, c8));
    buf.emit(Ins::new(Op::Load, ins.cls, ins.to, loc, Ref::None));
    buf.emit(Ins::new(Op::Load, ValCls::Kl, loc, ins.arg[0], Ref::None));
}

fn selvastart(fn_: &mut Fn, p: Params, ap: Ref, buf: &mut InsBuf) {
    let rsave = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    buf.emit(Ins::new(Op::Storel, ValCls::Kw, Ref::None, rsave, ap));
    let save_base = 2i32 + 8 * i32::from(fn_.vararg);
    let s = if p.stk > save_base {
        p.stk
    } else {
        2 + i32::from(p.ngp)
    };
    buf.emit(Ins::new(
        Op::Addr,
        ValCls::Kl,
        rsave,
        Ref::Slot(-s),
        Ref::None,
    ));
}

/// Lowers parameters, calls, returns, and variadic operations under the RV64 LP64D ABI.
pub fn rv64_abi(
    fn_: &mut Fn,
    types: &IndexVec<TypId, Typ>,
    _loop_info: Option<&mut LoopInfo>,
    dbg: Option<&mut DebugCtx<'_>>,
) -> Result<(), CompileError> {
    if fn_.blks.is_empty() {
        return Ok(());
    }

    let start = fn_.start;
    let par_end = fn_.blks[start]
        .ins
        .iter()
        .position(|ins| !ins.op.is_par())
        .unwrap_or(fn_.blks[start].ins.len());
    let old_start = std::mem::take(&mut fn_.blks[start].ins);
    let (params, mut new_start) = selpar(fn_, types, &old_start[..par_end])?;
    new_start.extend_from_slice(&old_start[par_end..]);
    fn_.blks[start].ins = new_start;

    // Process start block last so caller stack-blob allocations prepend to entry.
    let order: Vec<BlkId> = if fn_.rpo.is_empty() {
        fn_.blks
            .indices()
            .filter(|&bid| bid != start)
            .chain(std::iter::once(start))
            .collect()
    } else {
        fn_.rpo
            .iter()
            .copied()
            .filter(|&bid| bid != start)
            .chain(std::iter::once(start))
            .collect()
    };

    let mut il = Vec::new();
    order
        .into_iter()
        .try_for_each(|bid| -> Result<(), CompileError> {
            let old_ins = std::mem::take(&mut fn_.blks[bid].ins);
            let mut buf = InsBuf::with_capacity(old_ins.len() + 8);
            selret(bid, fn_, types, &mut buf)?;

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
                        let call_res =
                            selcall(fn_, types, &old_ins[arg_start..idx], ins, &mut buf, &mut il);
                        idx = arg_start;
                        call_res
                    }
                    Op::Vastart => {
                        selvastart(fn_, params, ins.arg[0], &mut buf);
                        Ok(())
                    }
                    Op::Vaarg => {
                        selvaarg(fn_, ins, &mut buf);
                        Ok(())
                    }
                    Op::Arg | Op::Argc | Op::Arge | Op::Argv => Err(CompileError::Internal {
                        pass: "rv64_abi",
                        message: format!("orphaned argument op {:?} without call", ins.op),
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
                il.iter().rev().copied().for_each(|ins| buf.emit(ins));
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
