//! RV64 instruction selection (`rv64/isel.c`).

use qbe_ir::{
    Align, BlkId, Cls, CmpF, CmpI, CmpKind, CompileError, Con, DebugFlags, DebugSink, EmitContext,
    Fn, Ins, InsBuf, JmpKind, MAX_ALLOC_BYTES, Op, Ref, SLOT_UNIT_BYTES, Sym, SymKind, UseInfo,
    ValCls, print_fn,
};

use crate::rv64::reg::RV64_OP_IMM;

#[inline]
fn memarg(arg_idx: Option<usize>, op: Op) -> bool {
    if op.is_load() || op == Op::Call {
        arg_idx == Some(0)
    } else if op.is_store() {
        arg_idx == Some(1)
    } else {
        false
    }
}

#[inline]
fn immarg(arg_idx: Option<usize>, op: Op) -> bool {
    RV64_OP_IMM[op as usize] && arg_idx == Some(1)
}

fn fixarg(
    r: &mut Ref,
    arg_idx: Option<usize>,
    cls: Cls,
    op: Op,
    buf: &mut InsBuf,
    fn_: &mut Fn,
    emit_ctx: &mut EmitContext,
) -> Result<(), CompileError> {
    let r0 = *r;
    let mut r1 = r0;
    match r0 {
        Ref::Con(cid) => {
            let c = fn_.cons[cid];
            if matches!(c, Con::Addr { .. }) && memarg(arg_idx, op) {
                return Ok(());
            }
            if cls.kbase() == Some(0)
                && immarg(arg_idx, op)
                && let Con::Bits { bits, .. } = c
            {
                let v = bits as i64;
                if (-2048..2048).contains(&v) {
                    return Ok(());
                }
            }
            let vk = ValCls::try_from(cls).unwrap_or(ValCls::Kl);
            r1 = Ref::Tmp(fn_.new_tmp(Some("isel"), vk.as_cls()));
            if vk.kbase() == 1 {
                let bits = match c {
                    Con::Bits { bits, .. } => bits,
                    _ => 0,
                };
                let n = emit_ctx.stash_bits(bits, if vk.is_wide() { 8 } else { 4 });
                let name = format!("\"{}fp{n}\"", emit_ctx.target.as_loc());
                let sym_id = emit_ctx.interner.intern(&name);
                let fp_con = Ref::Con(fn_.new_con(Con::Addr {
                    sym: Sym {
                        kind: SymKind::Glo,
                        id: sym_id,
                    },
                    offset: 0,
                }));
                buf.emit(Ins::new(Op::Load, vk, r1, fp_con, Ref::None));
            } else {
                buf.emit(Ins::new(Op::Copy, vk, r1, r0, Ref::None));
            }
        }
        Ref::Tmp(tid) => {
            if r0.is_reg() {
                return Ok(());
            }
            if let Some(slot) = fn_.tmps[tid].slot {
                if memarg(arg_idx, op) {
                    *r = Ref::Slot(slot);
                    return Ok(());
                }
                let vk = ValCls::try_from(cls).unwrap_or(ValCls::Kl);
                r1 = Ref::Tmp(fn_.new_tmp(Some("isel"), vk.as_cls()));
                buf.emit(Ins::new(Op::Addr, vk, r1, Ref::Slot(slot), Ref::None));
            } else if cls == Cls::Kw && fn_.tmps[tid].cls == Cls::Kl {
                r1 = Ref::Tmp(fn_.new_tmp(Some("isel"), Cls::Kw));
                buf.emit(Ins::new(Op::Extsw, ValCls::Kl, r1, r0, Ref::None));
            } else if cls != Cls::Kx && cls != Cls::Ke && cls != fn_.tmps[tid].cls {
                return Err(CompileError::Internal {
                    pass: "rv64_isel",
                    message: format!(
                        "mismatched operand class {cls:?} for temporary with class {:?}",
                        fn_.tmps[tid].cls
                    ),
                });
            }
        }
        _ => {}
    }
    *r = r1;
    Ok(())
}

fn salloc(rt: Ref, rs: Ref, buf: &mut InsBuf, fn_: &mut Fn) -> Result<usize, CompileError> {
    fn_.dynalloc = true;
    if let Some(cid) = rs.as_con() {
        let sz = fn_.cons[cid]
            .as_i64()
            .ok_or_else(|| CompileError::InvalidInput {
                context: fn_.name.clone(),
                message: "non-integer alloc size".into(),
            })?;
        if sz < 0 || (sz as u64) >= MAX_ALLOC_BYTES {
            return Err(CompileError::InvalidInput {
                context: fn_.name.clone(),
                message: format!("invalid alloc size {sz}"),
            });
        }
        let aligned = (sz + 15) & !15;
        let c_aligned = Ref::Con(fn_.get_con(aligned));
        Ok(buf.emit_idx(Ins::new(Op::Salloc, ValCls::Kl, rt, c_aligned, Ref::None)))
    } else {
        if let Some(tid) = rs.as_tmp()
            && fn_.tmps[tid].slot.is_some()
        {
            let to_name = rt.as_tmp().map(|t| fn_.tmps[t].name.as_str()).unwrap_or("");
            return Err(CompileError::InvalidInput {
                context: fn_.name.clone(),
                message: format!(
                    "unlikely alloc argument %{} for %{to_name}",
                    fn_.tmps[tid].name
                ),
            });
        }
        let r0 = Ref::Tmp(fn_.new_tmp(Some("isel"), Cls::Kl));
        let r1 = Ref::Tmp(fn_.new_tmp(Some("isel"), Cls::Kl));
        let idx = buf.emit_idx(Ins::new(Op::Salloc, ValCls::Kl, rt, r0, Ref::None));
        let cm16 = Ref::Con(fn_.get_con(-16));
        let c15 = Ref::Con(fn_.get_con(15));
        buf.emit(Ins::new(Op::And, ValCls::Kl, r0, r1, cm16));
        buf.emit(Ins::new(Op::Add, ValCls::Kl, r1, rs, c15));
        Ok(idx)
    }
}

fn negate(pr: &mut Ref, buf: &mut InsBuf, fn_: &mut Fn) {
    let r = Ref::Tmp(fn_.new_tmp(Some("isel"), Cls::Kw));
    let c1 = Ref::Con(fn_.get_con(1));
    buf.emit(Ins::new(Op::Xor, ValCls::Kw, *pr, r, c1));
    *pr = r;
}

fn fix_emitted_args(
    idx: usize,
    c0: Cls,
    c1: Cls,
    buf: &mut InsBuf,
    fn_: &mut Fn,
    emit_ctx: &mut EmitContext,
) -> Result<(), CompileError> {
    let op = buf[idx].op;
    let mut a0 = buf[idx].arg[0];
    let mut a1 = buf[idx].arg[1];
    fixarg(&mut a0, Some(0), c0, op, buf, fn_, emit_ctx)?;
    fixarg(&mut a1, Some(1), c1, op, buf, fn_, emit_ctx)?;
    buf[idx].arg = [a0, a1];
    Ok(())
}

fn selcmp(
    mut ins: Ins,
    ck: ValCls,
    cc: CmpKind,
    buf: &mut InsBuf,
    fn_: &mut Fn,
    emit_ctx: &mut EmitContext,
) -> Result<(), CompileError> {
    let ck_cls = ck.as_cls();
    match cc {
        CmpKind::Int(CmpI::Ieq) => {
            let r = Ref::Tmp(fn_.new_tmp(Some("isel"), ck_cls));
            buf.emit(Ins::new(Op::Reqz, ins.cls, ins.to, r, Ref::None));
            let idx = buf.emit_idx(Ins::new(Op::Xor, ck, r, ins.arg[0], ins.arg[1]));
            return fix_emitted_args(idx, ck_cls, ck_cls, buf, fn_, emit_ctx);
        }
        CmpKind::Int(CmpI::Ine) => {
            let r = Ref::Tmp(fn_.new_tmp(Some("isel"), ck_cls));
            buf.emit(Ins::new(Op::Rnez, ins.cls, ins.to, r, Ref::None));
            let idx = buf.emit_idx(Ins::new(Op::Xor, ck, r, ins.arg[0], ins.arg[1]));
            return fix_emitted_args(idx, ck_cls, ck_cls, buf, fn_, emit_ctx);
        }
        CmpKind::Flt(CmpF::Fo | CmpF::Fuo) => {
            if cc == CmpKind::Flt(CmpF::Fuo) {
                negate(&mut ins.to, buf, fn_);
            }
            let r0 = Ref::Tmp(fn_.new_tmp(Some("isel"), ins.cls.as_cls()));
            let r1 = Ref::Tmp(fn_.new_tmp(Some("isel"), ins.cls.as_cls()));
            buf.emit(Ins::new(Op::And, ins.cls, ins.to, r0, r1));
            let feq = if ck.is_wide() { Op::Ceqd } else { Op::Ceqs };
            let idx0 = buf.emit_idx(Ins::new(feq, ins.cls, r0, ins.arg[0], ins.arg[0]));
            fix_emitted_args(idx0, ck_cls, ck_cls, buf, fn_, emit_ctx)?;
            let idx1 = buf.emit_idx(Ins::new(feq, ins.cls, r1, ins.arg[1], ins.arg[1]));
            return fix_emitted_args(idx1, ck_cls, ck_cls, buf, fn_, emit_ctx);
        }
        _ => {}
    }

    let (swap, neg) = match cc {
        CmpKind::Int(int_cc) => {
            let (sign, swap, neg) = match int_cc {
                CmpI::Isge => (true, false, true),
                CmpI::Isgt => (true, true, false),
                CmpI::Isle => (true, true, true),
                CmpI::Islt => (true, false, false),
                CmpI::Iuge => (false, false, true),
                CmpI::Iugt => (false, true, false),
                CmpI::Iule => (false, true, true),
                CmpI::Iult => (false, false, false),
                CmpI::Ieq | CmpI::Ine => unreachable!(),
            };
            ins.op = if sign { Op::Csltl } else { Op::Cultl };
            (swap, neg)
        }
        CmpKind::Flt(flt_cc) => match flt_cc {
            CmpF::Feq | CmpF::Fge | CmpF::Fgt | CmpF::Fle | CmpF::Flt => (false, false),
            CmpF::Fne => {
                ins.op = if ck.is_wide() { Op::Ceqd } else { Op::Ceqs };
                (false, true)
            }
            CmpF::Fo | CmpF::Fuo => unreachable!(),
        },
    };

    if swap {
        ins.arg.swap(0, 1);
    }
    if neg {
        negate(&mut ins.to, buf, fn_);
    }
    let idx = buf.emit_idx(ins);
    fix_emitted_args(idx, ck_cls, ck_cls, buf, fn_, emit_ctx)
}

fn sel(
    ins: Ins,
    buf: &mut InsBuf,
    fn_: &mut Fn,
    emit_ctx: &mut EmitContext,
) -> Result<(), CompileError> {
    if ins.op.is_alloc() {
        let idx = salloc(ins.to, ins.arg[0], buf, fn_)?;
        let mut a0 = buf[idx].arg[0];
        fixarg(&mut a0, Some(0), Cls::Kl, Op::Salloc, buf, fn_, emit_ctx)?;
        buf[idx].arg[0] = a0;
        return Ok(());
    }
    if let Some((ck, cc)) = ins.op.is_cmp() {
        return selcmp(ins, ck, cc, buf, fn_, emit_ctx);
    }
    if ins.op != Op::Nop {
        let c0 = ins.arg_cls(0);
        let c1 = ins.arg_cls(1);
        let idx = buf.emit_idx(ins);
        fix_emitted_args(idx, c0, c1, buf, fn_, emit_ctx)?;
    }
    Ok(())
}

fn seljmp(
    bid: BlkId,
    buf: &mut InsBuf,
    fn_: &mut Fn,
    emit_ctx: &mut EmitContext,
) -> Result<(), CompileError> {
    if fn_.blks[bid].jmp.kind == JmpKind::Jnz {
        let mut arg = fn_.blks[bid].jmp.arg;
        fixarg(&mut arg, None, Cls::Kw, Op::Copy, buf, fn_, emit_ctx)?;
        fn_.blks[bid].jmp.arg = arg;
    }
    Ok(())
}

/// Performs RV64 instruction selection and fast static stack-slot assignment (`rv64/isel.c`).
pub fn rv64_isel(
    fn_: &mut Fn,
    _use_info: &mut UseInfo,
    emit_ctx: &mut EmitContext,
    dbg: Option<&mut DebugSink<'_>>,
) -> Result<(), CompileError> {
    if fn_.blks.is_empty() {
        return Ok(());
    }

    let start = fn_.start;
    // Order Alloc4 -> Alloc8 -> Alloc16 so higher-aligned static slots align against frame top.
    [
        (Op::Alloc4, 4u64, Align::ALIGN4),
        (Op::Alloc8, 8u64, Align::ALIGN8),
        (Op::Alloc16, 16u64, Align::ALIGN16),
    ]
    .into_iter()
    .try_for_each(|(al_op, align_bytes, align)| -> Result<(), CompileError> {
        let mut stopped = false;
        let len = fn_.blks[start].ins.len();
        (0..len).try_for_each(|idx| -> Result<(), CompileError> {
            if stopped {
                return Ok(());
            }
            let ins = fn_.blks[start].ins[idx];
            if ins.op != al_op {
                return Ok(());
            }
            let Some(cid) = ins.arg[0].as_con() else {
                stopped = true;
                return Ok(());
            };
            let sz = fn_.cons[cid]
                .as_i64()
                .ok_or_else(|| CompileError::InvalidInput {
                    context: fn_.name.clone(),
                    message: "non-integer alloc size".into(),
                })?;
            if sz < 0 || (sz as u64) >= MAX_ALLOC_BYTES {
                return Err(CompileError::InvalidInput {
                    context: fn_.name.clone(),
                    message: format!("invalid alloc size {sz}"),
                });
            }
            let rounded = (sz as u64).next_multiple_of(align_bytes);
            // `rounded <= MAX_ALLOC_BYTES` because `MAX_ALLOC_BYTES` is 16-byte aligned.
            let units = (rounded / SLOT_UNIT_BYTES) as i32;
            let next_slot =
                fn_.slot
                    .checked_add(units)
                    .ok_or_else(|| CompileError::InvalidInput {
                        context: fn_.name.clone(),
                        message: "alloc too large".into(),
                    })?;
            if let Some(tid) = ins.to.as_tmp() {
                fn_.tmps[tid].slot = Some(fn_.slot);
            }
            fn_.slot = next_slot;
            fn_.salign = fn_.salign.max(align);
            fn_.blks[start].ins[idx] = Ins::nop();
            Ok(())
        })
    })?;

    let blocks: Vec<BlkId> = if fn_.rpo.is_empty() {
        fn_.blks.indices().collect()
    } else {
        fn_.rpo.clone()
    };

    blocks
        .into_iter()
        .try_for_each(|bid| -> Result<(), CompileError> {
            let mut buf = InsBuf::with_capacity(fn_.blks[bid].ins.len() + 8);
            let succs = [fn_.blks[bid].s1, fn_.blks[bid].s2];
            succs
                .into_iter()
                .flatten()
                .try_for_each(|sb| -> Result<(), CompileError> {
                    let nphis = fn_.blks[sb].phis.len();
                    (0..nphis).try_for_each(|p_idx| -> Result<(), CompileError> {
                        let phi_cls = fn_.blks[sb].phis[p_idx].cls.as_cls();
                        let nargs = fn_.blks[sb].phis[p_idx].args.len();
                        (0..nargs).try_for_each(|a_idx| -> Result<(), CompileError> {
                            let (pred, mut arg) = fn_.blks[sb].phis[p_idx].args[a_idx];
                            if pred == bid {
                                fixarg(&mut arg, None, phi_cls, Op::Copy, &mut buf, fn_, emit_ctx)?;
                                fn_.blks[sb].phis[p_idx].args[a_idx].1 = arg;
                            }
                            Ok(())
                        })
                    })
                })?;

            seljmp(bid, &mut buf, fn_, emit_ctx)?;
            let old_ins = std::mem::take(&mut fn_.blks[bid].ins);
            old_ins
                .into_iter()
                .rev()
                .try_for_each(|ins| sel(ins, &mut buf, fn_, emit_ctx))?;
            fn_.blks[bid].ins = buf.finish();
            Ok(())
        })?;

    if let Some(sink) = dbg
        && sink.is_enabled(DebugFlags::I)
    {
        writeln!(sink.out, "\n> After instruction selection:")?;
        print_fn(fn_, &emit_ctx.interner, sink.out)?;
    }

    Ok(())
}
