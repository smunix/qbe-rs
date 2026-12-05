//! ARM64 AAPCS64 and Apple Darwin ABI lowering (`arm64/abi.c`).

use itertools::Itertools;
use qbe_ir::{
    Align, Blk, BlkId, Cls, CompileError, DebugCtx, DebugFlags, Fn, IndexVec, Ins, InsBuf, Jmp,
    JmpKind, LoopInfo, Op, Phi, Ref, SecondaryMap, TmpId, Typ, TypId, ValCls, alloc_op_for_align,
    print_fn,
};

use crate::arm64::reg::{
    R0, R1, R2, R3, R4, R5, R6, R7, R8, R9, SP, V0, V1, V2, V3, V4, V5, V6, V7,
};

pub const CSTK: u8 = 1;
pub const CPTR: u8 = 2;

const GPREG: [u8; 8] = [R0, R1, R2, R3, R4, R5, R6, R7];
const FPREG: [u8; 8] = [V0, V1, V2, V3, V4, V5, V6, V7];

/// Classified ABI passing/return representation for a scalar or aggregate operand.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct Class {
    pub class: u8,
    pub ishfa: bool,
    pub hfa_base: Cls,
    pub hfa_size: u8,
    pub size: u64,
    pub align: u64,
    pub ty_size: u64,
    pub ty_align: Align,
    pub nreg: u8,
    pub ngp: u8,
    pub nfp: u8,
    pub reg: [u8; 4],
    pub cls: [ValCls; 4],
}

impl Default for Class {
    fn default() -> Self {
        Self {
            class: 0,
            ishfa: false,
            hfa_base: Cls::Kx,
            hfa_size: 0,
            size: 0,
            align: 0,
            ty_size: 0,
            ty_align: Align::BYTE,
            nreg: 0,
            ngp: 0,
            nfp: 0,
            reg: [0; 4],
            cls: [ValCls::Kw; 4],
        }
    }
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
struct Params {
    ngp: u8,
    nfp: u8,
    stk: u64,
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

#[inline]
const fn ext_op_from_ret(kind: JmpKind) -> Option<Op> {
    match kind {
        JmpKind::Retsb => Some(Op::Extsb),
        JmpKind::Retub => Some(Op::Extub),
        JmpKind::Retsh => Some(Op::Extsh),
        JmpKind::Retuh => Some(Op::Extuh),
        _ => None,
    }
}

#[inline]
const fn ext_op_from_arg(op: Op) -> Option<Op> {
    match op {
        Op::Argsb => Some(Op::Extsb),
        Op::Argub => Some(Op::Extub),
        Op::Argsh => Some(Op::Extsh),
        Op::Arguh => Some(Op::Extuh),
        _ => None,
    }
}

#[inline]
const fn load_op_from_par(op: Op) -> Op {
    match op {
        Op::Parsb => Op::Loadsb,
        Op::Parub => Op::Loadub,
        Op::Parsh => Op::Loadsh,
        Op::Paruh => Op::Loaduh,
        _ => Op::Load,
    }
}

#[inline]
const fn align_up(x: u64, al: u64) -> u64 {
    if al <= 1 { x } else { (x + al - 1) & !(al - 1) }
}

/// Decodes return registers and `[int_count, fp_count]` from an ARM64 `Ref::Call` summary.
pub fn arm64_retregs(call_ref: Ref) -> (u64, [u8; 2]) {
    let val = call_ref.as_call().unwrap_or(0);
    let ngp = (val & 3) as u8;
    let nfp = ((val >> 2) & 7) as u8;
    let gp_mask = (0..ngp).fold(0u64, |acc, i| acc | (1u64 << (R0 + i)));
    let fp_mask = (0..nfp).fold(0u64, |acc, i| acc | (1u64 << (V0 + i)));
    (gp_mask | fp_mask, [ngp, nfp])
}

/// Decodes argument registers and `[int_count, fp_count]` from an ARM64 `Ref::Call` summary.
pub fn arm64_argregs(call_ref: Ref) -> (u64, [u8; 2]) {
    let val = call_ref.as_call().unwrap_or(0);
    let ngp = ((val >> 5) & 15) as u8;
    let nfp = ((val >> 9) & 15) as u8;
    let x8 = ((val >> 13) & 1) as u8;
    let x9 = ((val >> 14) & 1) as u8;
    let gp_mask = (0..ngp).fold(0u64, |acc, i| acc | (1u64 << (R0 + i)));
    let fp_mask = (0..nfp).fold(0u64, |acc, i| acc | (1u64 << (V0 + i)));
    let mask = gp_mask | fp_mask | (u64::from(x8) << R8) | (u64::from(x9) << R9);
    (mask, [ngp + x8 + x9, nfp])
}

/// Classifies an aggregate type under AAPCS64 using direct O(RLE) HFA inspection.
pub fn typclass(
    ty: &Typ,
    types: &IndexVec<TypId, Typ>,
    gp_start: usize,
    fp_start: usize,
) -> Result<Class, CompileError> {
    if ty.align > Align::ALIGN8 {
        return Err(CompileError::InvalidInput {
            context: "arm64_abi".into(),
            message: "alignments larger than 8 are not supported".into(),
        });
    }

    let sz = align_up(ty.size, 8);
    let mut c = Class {
        align: 8,
        size: sz,
        ty_size: ty.size,
        ty_align: ty.align,
        ..Class::default()
    };

    if let Some(hfa) = ty.classify_arm64_hfa(types) {
        c.ishfa = true;
        c.hfa_base = hfa.base;
        c.hfa_size = hfa.count;
        let base_cls = ValCls::try_from(hfa.base).unwrap_or(ValCls::Kw);
        (0..usize::from(hfa.count)).for_each(|n| {
            c.reg[n] = FPREG.get(fp_start + n).copied().unwrap_or(0);
            c.cls[n] = base_cls;
        });
        c.nfp = hfa.count;
        c.nreg = hfa.count;
    } else if ty.is_dark || sz > 16 || sz == 0 {
        c.class |= CPTR;
        c.size = 8;
        c.ngp = 1;
        c.reg[0] = GPREG.get(gp_start).copied().unwrap_or(0);
        c.cls[0] = ValCls::Kl;
    } else {
        let count = (sz / 8) as usize;
        (0..count).for_each(|n| {
            c.reg[n] = GPREG.get(gp_start + n).copied().unwrap_or(0);
            c.cls[n] = ValCls::Kl;
        });
        c.ngp = count as u8;
        c.nreg = count as u8;
    }

    Ok(c)
}

fn sttmps(cls: &[ValCls], mem: Ref, fn_: &mut Fn, buf: &mut InsBuf) -> Vec<Ref> {
    let mut off = 0u64;
    cls.iter()
        .copied()
        .map(|k| {
            let tmp = Ref::Tmp(fn_.new_tmp(Some("abi"), k.as_cls()));
            let addr = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
            let coff = Ref::Con(fn_.get_con(off as i64));
            buf.emit(Ins::new(store_op(k), ValCls::Kw, Ref::None, tmp, addr));
            buf.emit(Ins::new(Op::Add, ValCls::Kl, addr, mem, coff));
            off += if k.is_wide() { 8 } else { 4 };
            tmp
        })
        .collect()
}

fn ldregs(regs: &[u8], cls: &[ValCls], mem: Ref, fn_: &mut Fn, buf: &mut InsBuf) {
    let mut off = 0u64;
    regs.iter()
        .copied()
        .zip_eq(cls.iter().copied())
        .for_each(|(r, k)| {
            let addr = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
            let coff = Ref::Con(fn_.get_con(off as i64));
            buf.emit(Ins::new(
                Op::Load,
                k,
                Ref::Tmp(TmpId(u32::from(r))),
                addr,
                Ref::None,
            ));
            buf.emit(Ins::new(Op::Add, ValCls::Kl, addr, mem, coff));
            off += if k.is_wide() { 8 } else { 4 };
        });
}

fn blit_size(bytes: u64, context: &str) -> Result<i32, CompileError> {
    i32::try_from(bytes).map_err(|_| CompileError::InvalidInput {
        context: context.into(),
        message: format!("aggregate blit size {bytes} overflows 32-bit signed integer"),
    })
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
            pass: "arm64_abi",
            message: "retc in function without return type".into(),
        })?;
        let cr = typclass(&types[retty], types, 0, 0)?;
        if (cr.class & CPTR) != 0 {
            if fn_.retr.as_tmp().is_none() {
                return Err(CompileError::Internal {
                    pass: "arm64_abi",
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
            let n = usize::from(cr.nreg);
            ldregs(&cr.reg[..n], &cr.cls[..n], r, fn_, buf);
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
                    pass: "arm64_abi",
                    message: format!("unexpected return kind {other:?} in arm64_abi"),
                });
            }
        };
        if k.kbase() == 0 {
            buf.emit(Ins::new(
                Op::Copy,
                k,
                Ref::Tmp(TmpId(u32::from(R0))),
                r,
                Ref::None,
            ));
            1u32
        } else {
            buf.emit(Ins::new(
                Op::Copy,
                k,
                Ref::Tmp(TmpId(u32::from(V0))),
                r,
                Ref::None,
            ));
            1u32 << 2
        }
    };

    fn_.blks[bid].jmp.arg = Ref::Call(cty);
    Ok(())
}

fn argsclass(
    ins: &[Ins],
    types: &IndexVec<TypId, Typ>,
    is_apple: bool,
) -> Result<(u32, Vec<Class>), CompileError> {
    let mut va = false;
    let mut envc = 0u32;
    let mut gp_idx = 0usize;
    let mut fp_idx = 0usize;
    let mut ngp = 8u8;
    let mut nfp = 8u8;

    let classes: Vec<Class> = ins
        .iter()
        .map(|i| {
            let mut c = Class::default();
            match i.op {
                Op::Argsb | Op::Argub | Op::Parsb | Op::Parub => {
                    c.size = 1;
                    classify_scalar(
                        i.cls,
                        &mut c,
                        va,
                        &mut gp_idx,
                        &mut fp_idx,
                        &mut ngp,
                        &mut nfp,
                    );
                }
                Op::Argsh | Op::Arguh | Op::Parsh | Op::Paruh => {
                    c.size = 2;
                    classify_scalar(
                        i.cls,
                        &mut c,
                        va,
                        &mut gp_idx,
                        &mut fp_idx,
                        &mut ngp,
                        &mut nfp,
                    );
                }
                Op::Par | Op::Arg => {
                    c.size = if is_apple && !i.cls.is_wide() { 4 } else { 8 };
                    classify_scalar(
                        i.cls,
                        &mut c,
                        va,
                        &mut gp_idx,
                        &mut fp_idx,
                        &mut ngp,
                        &mut nfp,
                    );
                }
                Op::Parc | Op::Argc => {
                    let tid = i.arg[0].as_type().ok_or_else(|| CompileError::Internal {
                        pass: "arm64_abi",
                        message: "parc/argc missing type operand".into(),
                    })?;
                    c = typclass(&types[tid], types, gp_idx, fp_idx)?;
                    if c.ngp <= ngp {
                        if c.nfp <= nfp {
                            ngp -= c.ngp;
                            nfp -= c.nfp;
                            gp_idx += usize::from(c.ngp);
                            fp_idx += usize::from(c.nfp);
                        } else {
                            nfp = 0;
                            c.class |= CSTK;
                        }
                    } else {
                        ngp = 0;
                        c.class |= CSTK;
                    }
                }
                Op::Pare | Op::Arge => {
                    c.reg[0] = R9;
                    c.cls[0] = ValCls::Kl;
                    envc = 1;
                }
                Op::Argv => {
                    va = is_apple;
                }
                other => {
                    return Err(CompileError::Internal {
                        pass: "arm64_abi",
                        message: format!("unexpected op {other:?} in argsclass"),
                    });
                }
            }
            Ok(c)
        })
        .try_collect()?;

    let cty = (envc << 14) | ((gp_idx as u32) << 5) | ((fp_idx as u32) << 9);
    Ok((cty, classes))
}

fn classify_scalar(
    cls: ValCls,
    c: &mut Class,
    va: bool,
    gp_idx: &mut usize,
    fp_idx: &mut usize,
    ngp: &mut u8,
    nfp: &mut u8,
) {
    c.align = c.size;
    c.cls[0] = cls;
    if va {
        c.class |= CSTK;
        c.size = 8;
        c.align = 8;
    } else if cls.kbase() == 0 && *ngp > 0 {
        *ngp -= 1;
        c.reg[0] = GPREG[*gp_idx];
        *gp_idx += 1;
    } else if cls.kbase() == 1 && *nfp > 0 {
        *nfp -= 1;
        c.reg[0] = FPREG[*fp_idx];
        *fp_idx += 1;
    } else {
        c.class |= CSTK;
    }
}

fn stkblob(r: Ref, c: &Class, fn_: &mut Fn, il: &mut Vec<Ins>) -> Result<(), CompileError> {
    let op = alloc_op_for_align(c.ty_align)?;
    let sz = if (c.class & CPTR) != 0 {
        c.ty_size
    } else {
        c.size
    };
    let csz = Ref::Con(fn_.get_con(sz as i64));
    il.push(Ins::new(op, ValCls::Kl, r, csz, Ref::None));
    Ok(())
}

fn selcall(
    fn_: &mut Fn,
    types: &IndexVec<TypId, Typ>,
    raw_args: &[Ins],
    call_ins: Ins,
    is_apple: bool,
    buf: &mut InsBuf,
    il: &mut Vec<Ins>,
) -> Result<(), CompileError> {
    let mut args = raw_args.to_vec();
    let (mut cty, ca) = argsclass(&args, types, is_apple)?;

    let mut stk = 0u64;
    args.iter_mut()
        .zip_eq(&ca)
        .try_for_each(|(arg, c)| -> Result<(), CompileError> {
            if (c.class & CPTR) != 0 {
                let tmp = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
                arg.arg[0] = tmp;
                stkblob(tmp, c, fn_, il)?;
                arg.op = Op::Arg;
            }
            if (c.class & CSTK) != 0 {
                stk = align_up(stk, c.align) + c.size;
            }
            Ok(())
        })?;
    stk = align_up(stk, 16);
    let rstk = Ref::Con(fn_.get_con(stk as i64));
    if stk != 0 {
        buf.emit(Ins::new(
            Op::Add,
            ValCls::Kl,
            Ref::Tmp(TmpId(u32::from(SP))),
            Ref::Tmp(TmpId(u32::from(SP))),
            rstk,
        ));
    }

    if let Some(retty) = call_ins.arg[1].as_type() {
        let cr = typclass(&types[retty], types, 0, 0)?;
        stkblob(call_ins.to, &cr, fn_, il)?;
        cty |= (u32::from(cr.nfp) << 2) | u32::from(cr.ngp);
        if (cr.class & CPTR) != 0 {
            // `spill::dopm` expects calls returning via hidden pointer to be followed by a register copy.
            cty |= (1 << 13) | 1;
            buf.emit(Ins::new(
                Op::Copy,
                ValCls::Kw,
                Ref::None,
                Ref::Tmp(TmpId(u32::from(R0))),
                Ref::None,
            ));
        } else {
            let n = usize::from(cr.nreg);
            let tmps = sttmps(&cr.cls[..n], call_ins.to, fn_, buf);
            (0..n).for_each(|idx| {
                buf.emit(Ins::new(
                    Op::Copy,
                    cr.cls[idx],
                    tmps[idx],
                    Ref::Tmp(TmpId(u32::from(cr.reg[idx]))),
                    Ref::None,
                ));
            });
        }
    } else if call_ins.cls.kbase() == 0 {
        buf.emit(Ins::new(
            Op::Copy,
            call_ins.cls,
            call_ins.to,
            Ref::Tmp(TmpId(u32::from(R0))),
            Ref::None,
        ));
        cty |= 1;
    } else {
        buf.emit(Ins::new(
            Op::Copy,
            call_ins.cls,
            call_ins.to,
            Ref::Tmp(TmpId(u32::from(V0))),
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

    if (cty & (1 << 13)) != 0 {
        buf.emit(Ins::new(
            Op::Copy,
            ValCls::Kl,
            Ref::Tmp(TmpId(u32::from(R8))),
            call_ins.to,
            Ref::None,
        ));
    }

    args.iter()
        .zip_eq(&ca)
        .filter(|(_, c)| (c.class & CSTK) == 0)
        .for_each(|(arg, c)| {
            if arg.op == Op::Arg || arg.op == Op::Arge || arg.op.is_arg_bh() {
                buf.emit(Ins::new(
                    Op::Copy,
                    c.cls[0],
                    Ref::Tmp(TmpId(u32::from(c.reg[0]))),
                    arg.arg[0],
                    Ref::None,
                ));
            } else if arg.op == Op::Argc {
                let n = usize::from(c.nreg);
                ldregs(&c.reg[..n], &c.cls[..n], arg.arg[1], fn_, buf);
            }
        });

    let mut off = 0u64;
    args.iter()
        .zip_eq(&ca)
        .filter(|(_, c)| (c.class & CSTK) != 0)
        .try_for_each(|(arg, c)| -> Result<(), CompileError> {
            off = align_up(off, c.align);
            let addr = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
            if arg.op == Op::Arg || arg.op.is_arg_bh() {
                let op = match c.size {
                    1 => Op::Storeb,
                    2 => Op::Storeh,
                    4 | 8 => store_op(c.cls[0]),
                    other => {
                        return Err(CompileError::Internal {
                            pass: "arm64_abi",
                            message: format!("unexpected stack arg size {other}"),
                        });
                    }
                };
                buf.emit(Ins::new(op, ValCls::Kw, Ref::None, arg.arg[0], addr));
            } else {
                let sz = blit_size(c.size, &fn_.name)?;
                buf.emit(Ins::new(
                    Op::Blit1,
                    ValCls::Kw,
                    Ref::None,
                    Ref::Int(sz),
                    Ref::None,
                ));
                buf.emit(Ins::new(Op::Blit0, ValCls::Kw, Ref::None, arg.arg[1], addr));
            }
            let coff = Ref::Con(fn_.get_con(off as i64));
            buf.emit(Ins::new(
                Op::Add,
                ValCls::Kl,
                addr,
                Ref::Tmp(TmpId(u32::from(SP))),
                coff,
            ));
            off += c.size;
            Ok(())
        })?;

    if stk != 0 {
        buf.emit(Ins::new(
            Op::Sub,
            ValCls::Kl,
            Ref::Tmp(TmpId(u32::from(SP))),
            Ref::Tmp(TmpId(u32::from(SP))),
            rstk,
        ));
    }

    args.iter()
        .zip_eq(&ca)
        .filter(|(_, c)| (c.class & CPTR) != 0)
        .try_for_each(|(arg, c)| -> Result<(), CompileError> {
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
            Ok(())
        })
}

fn selpar(
    fn_: &mut Fn,
    types: &IndexVec<TypId, Typ>,
    pars: &[Ins],
    is_apple: bool,
) -> Result<(Params, Vec<Ins>), CompileError> {
    let mut buf = InsBuf::with_capacity(pars.len() * 2 + 4);
    let (cty, ca) = argsclass(pars, types, is_apple)?;
    fn_.reg = arm64_argregs(Ref::Call(cty)).0;

    let mut il = Vec::new();
    let mut tmps = Vec::new();
    pars.iter()
        .zip_eq(&ca)
        .filter(|(p, c)| p.op == Op::Parc && (c.class & (CPTR | CSTK)) == 0)
        .try_for_each(|(p, c)| -> Result<(), CompileError> {
            let n = usize::from(c.nreg);
            tmps.extend(sttmps(&c.cls[..n], p.to, fn_, &mut buf));
            stkblob(p.to, c, fn_, &mut il)
        })?;

    il.into_iter().rev().for_each(|ins| buf.emit(ins));

    if let Some(retty) = fn_.retty {
        let cr = typclass(&types[retty], types, 0, 0)?;
        if (cr.class & CPTR) != 0 {
            let retr = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
            fn_.retr = retr;
            buf.emit(Ins::new(
                Op::Copy,
                ValCls::Kl,
                retr,
                Ref::Tmp(TmpId(u32::from(R8))),
                Ref::None,
            ));
            fn_.reg |= 1u64 << R8;
        }
    }

    let mut tmp_iter = tmps.into_iter();
    let mut off = 0u64;
    pars.iter()
        .zip_eq(&ca)
        .try_for_each(|(p, c)| -> Result<(), CompileError> {
            if p.op == Op::Parc && (c.class & CPTR) == 0 {
                if (c.class & CSTK) != 0 {
                    off = align_up(off, c.align);
                    if let Some(tid) = p.to.as_tmp() {
                        fn_.tmps[tid].slot = Some(-((off + 2) as i32));
                    }
                    off += c.size;
                } else {
                    let n = usize::from(c.nreg);
                    (0..n).try_for_each(|idx| -> Result<(), CompileError> {
                        let dst = tmp_iter.next().ok_or_else(|| CompileError::Internal {
                            pass: "arm64_abi",
                            message: "missing parameter temporary".into(),
                        })?;
                        buf.emit(Ins::new(
                            Op::Copy,
                            c.cls[idx],
                            dst,
                            Ref::Tmp(TmpId(u32::from(c.reg[idx]))),
                            Ref::None,
                        ));
                        Ok(())
                    })?;
                }
            } else if (c.class & CSTK) != 0 {
                off = align_up(off, c.align);
                let op = if p.op.is_par_bh() {
                    load_op_from_par(p.op)
                } else {
                    Op::Load
                };
                buf.emit(Ins::new(
                    op,
                    c.cls[0],
                    p.to,
                    Ref::Slot(-((off + 2) as i32)),
                    Ref::None,
                ));
                off += c.size;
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
        stk: align_up(off, 8),
        ngp: ((cty >> 5) & 15) as u8,
        nfp: ((cty >> 9) & 15) as u8,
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

fn apple_selvaarg(fn_: &mut Fn, ins: Ins, buf: &mut InsBuf) {
    let c8 = Ref::Con(fn_.get_con(8));
    let ap = ins.arg[0];
    let stk8 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    let stk = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));

    buf.emit(Ins::new(Op::Storel, ValCls::Kw, Ref::None, stk8, ap));
    buf.emit(Ins::new(Op::Add, ValCls::Kl, stk8, stk, c8));
    buf.emit(Ins::new(Op::Load, ins.cls, ins.to, stk, Ref::None));
    buf.emit(Ins::new(Op::Load, ValCls::Kl, stk, ap, Ref::None));
}

fn arm64_selvaarg(
    fn_: &mut Fn,
    bid: BlkId,
    ins: Ins,
    buf: &mut InsBuf,
    visits: &mut SecondaryMap<BlkId, u32>,
    loop_info: &mut Option<&mut LoopInfo>,
) {
    let c8 = Ref::Con(fn_.get_con(8));
    let c16 = Ref::Con(fn_.get_con(16));
    let c24 = Ref::Con(fn_.get_con(24));
    let c28 = Ref::Con(fn_.get_con(28));
    let ap = ins.arg[0];
    let isgp = ins.cls.kbase() == 0;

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
        if isgp { c24 } else { c28 },
    ));
    buf.emit(Ins::new(
        Op::Add,
        ValCls::Kw,
        r0,
        nr,
        if isgp { c8 } else { c16 },
    ));
    let r0 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    let r1 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    buf.emit(Ins::new(Op::Add, ValCls::Kl, lreg, r1, nr));
    buf.emit(Ins::new(Op::Load, ValCls::Kl, r1, r0, Ref::None));
    buf.emit(Ins::new(
        Op::Add,
        ValCls::Kl,
        r0,
        ap,
        if isgp { c8 } else { c16 },
    ));
    let breg = split(fn_, bid, buf, visits, loop_info);
    fn_.blks[breg].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
    fn_.blks[breg].s1 = Some(b0);

    let lstk = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    let r0 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    buf.emit(Ins::new(Op::Storel, ValCls::Kw, Ref::None, r0, ap));
    buf.emit(Ins::new(Op::Add, ValCls::Kl, r0, lstk, c8));
    buf.emit(Ins::new(Op::Load, ValCls::Kl, lstk, ap, Ref::None));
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
    buf.emit(Ins::new(Op::Csltw, ValCls::Kw, r1, nr, Ref::CON_Z));
    buf.emit(Ins::new(Op::Loadsw, ValCls::Kl, nr, r0, Ref::None));
    buf.emit(Ins::new(
        Op::Add,
        ValCls::Kl,
        r0,
        ap,
        if isgp { c24 } else { c28 },
    ));
}

fn apple_selvastart(fn_: &mut Fn, p: Params, ap: Ref, buf: &mut InsBuf) {
    let off = Ref::Con(fn_.get_con(p.stk as i64));
    let stk = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    let arg = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));

    buf.emit(Ins::new(Op::Storel, ValCls::Kw, Ref::None, arg, ap));
    buf.emit(Ins::new(Op::Add, ValCls::Kl, arg, stk, off));
    buf.emit(Ins::new(
        Op::Addr,
        ValCls::Kl,
        stk,
        Ref::Slot(-1),
        Ref::None,
    ));
}

fn arm64_selvastart(fn_: &mut Fn, p: Params, ap: Ref, buf: &mut InsBuf) {
    let rsave = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));

    let r0 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    let c_stk = Ref::Con(fn_.get_con((p.stk + 192) as i64));
    buf.emit(Ins::new(Op::Storel, ValCls::Kw, Ref::None, r0, ap));
    buf.emit(Ins::new(Op::Add, ValCls::Kl, r0, rsave, c_stk));

    let r0 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    let r1 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    let c64 = Ref::Con(fn_.get_con(64));
    let c8 = Ref::Con(fn_.get_con(8));
    buf.emit(Ins::new(Op::Storel, ValCls::Kw, Ref::None, r1, r0));
    buf.emit(Ins::new(Op::Add, ValCls::Kl, r1, rsave, c64));
    buf.emit(Ins::new(Op::Add, ValCls::Kl, r0, ap, c8));

    let r0 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    let r1 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    let c192 = Ref::Con(fn_.get_con(192));
    let c16 = Ref::Con(fn_.get_con(16));
    buf.emit(Ins::new(Op::Storel, ValCls::Kw, Ref::None, r1, r0));
    buf.emit(Ins::new(Op::Add, ValCls::Kl, r1, rsave, c192));
    buf.emit(Ins::new(
        Op::Addr,
        ValCls::Kl,
        rsave,
        Ref::Slot(-1),
        Ref::None,
    ));
    buf.emit(Ins::new(Op::Add, ValCls::Kl, r0, ap, c16));

    let r0 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    let c_gp = Ref::Con(fn_.get_con((i64::from(p.ngp) - 8) * 8));
    let c24 = Ref::Con(fn_.get_con(24));
    buf.emit(Ins::new(Op::Storew, ValCls::Kw, Ref::None, c_gp, r0));
    buf.emit(Ins::new(Op::Add, ValCls::Kl, r0, ap, c24));

    let r0 = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
    let c_fp = Ref::Con(fn_.get_con((i64::from(p.nfp) - 8) * 16));
    let c28 = Ref::Con(fn_.get_con(28));
    buf.emit(Ins::new(Op::Storew, ValCls::Kw, Ref::None, c_fp, r0));
    buf.emit(Ins::new(Op::Add, ValCls::Kl, r0, ap, c28));
}

/// Lowers ARM64 parameters, calls, returns, and variadic operations (`arm64/abi.c:arm64_abi`).
pub fn arm64_abi(
    fn_: &mut Fn,
    types: &IndexVec<TypId, Typ>,
    is_apple: bool,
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
    let (params, lowered_pars) = selpar(fn_, types, &pars, is_apple)?;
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
    let mut il = Vec::new();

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
                            is_apple,
                            &mut buf,
                            &mut il,
                        );
                        idx = arg_start;
                        r
                    }
                    Op::Vastart => {
                        if is_apple {
                            apple_selvastart(fn_, params, ins.arg[0], &mut buf);
                        } else {
                            arm64_selvastart(fn_, params, ins.arg[0], &mut buf);
                        }
                        Ok(())
                    }
                    Op::Vaarg => {
                        if is_apple {
                            apple_selvaarg(fn_, ins, &mut buf);
                        } else {
                            arm64_selvaarg(fn_, bid, ins, &mut buf, &mut visits, &mut loop_info);
                        }
                        Ok(())
                    }
                    op if op.is_arg() => Err(CompileError::Internal {
                        pass: "arm64_abi",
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

/// Pre-ABI pass for `arm64_apple` inserting sign/zero extensions on sub-word call arguments and returns (`arm64/abi.c:apple_extsb`).
pub fn apple_extsb(fn_: &mut Fn, dbg: Option<&mut DebugCtx<'_>>) -> Result<(), CompileError> {
    let blocks: Vec<BlkId> = if fn_.rpo.is_empty() {
        fn_.blks.indices().collect()
    } else {
        fn_.rpo.clone()
    };

    blocks
        .into_iter()
        .try_for_each(|bid| -> Result<(), CompileError> {
            let mut buf = InsBuf::with_capacity(fn_.blks[bid].ins.len() + 4);
            let jmp = fn_.blks[bid].jmp;
            if let Some(ext_op) = ext_op_from_ret(jmp.kind) {
                let r = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kw));
                buf.emit(Ins::new(ext_op, ValCls::Kw, r, jmp.arg, Ref::None));
                fn_.blks[bid].jmp.arg = r;
                fn_.blks[bid].jmp.kind = JmpKind::Retw;
            }

            let old_ins = std::mem::take(&mut fn_.blks[bid].ins);
            let mut idx = old_ins.len();

            std::iter::from_fn(|| {
                if idx == 0 {
                    return None;
                }
                idx -= 1;
                let ins = old_ins[idx];
                buf.emit(ins);
                if ins.op != Op::Call {
                    return Some(Ok(()));
                }
                let arg_start = old_ins[..idx]
                    .iter()
                    .rposition(|x| !x.op.is_arg())
                    .map_or(0, |p| p + 1);
                let mut exts: Vec<(Op, Ref, Ref)> = Vec::new();
                old_ins[arg_start..idx]
                    .iter()
                    .rev()
                    .copied()
                    .for_each(|mut arg| {
                        if let Some(ext_op) = ext_op_from_arg(arg.op) {
                            let t = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
                            exts.push((ext_op, t, arg.arg[0]));
                            arg.arg[0] = t;
                        }
                        buf.emit(arg);
                    });
                exts.into_iter().for_each(|(ext_op, dst, src)| {
                    buf.emit(Ins::new(ext_op, ValCls::Kw, dst, src, Ref::None));
                });
                idx = arg_start;
                Some(Ok(()))
            })
            .try_for_each(|r: Result<(), CompileError>| r)?;

            fn_.blks[bid].ins = buf.finish();
            Ok(())
        })?;

    if let Some(ctx) = dbg
        && ctx.is_enabled(DebugFlags::A)
    {
        writeln!(ctx.out, "\n> After Apple pre-ABI:")?;
        print_fn(fn_, ctx.interner, ctx.out)?;
    }

    Ok(())
}
