//! ARM64 instruction selection, immediate classification, and flag fusion (`arm64/isel.c`).

use qbe_ir::{
    BlkId, Cls, CompileError, Con, DebugFlags, DebugSink, EmitContext, Fn, Ins, InsBuf, JmpKind,
    MAX_ALLOC_BYTES, Op, Ref, SLOT_UNIT_BYTES, Sym, SymKind, TmpId, UseInfo, ValCls, print_fn,
};

use crate::arm64::reg::R0;

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum ImmKind {
    Other,
    Plo12,
    Phi12,
    Plo24,
    Nlo12,
    Nhi12,
    Nlo24,
}

fn classify_imm(c: &Con, cls: ValCls) -> (ImmKind, i64) {
    let Con::Bits { bits, .. } = *c else {
        return (ImmKind::Other, 0);
    };
    let mut n = bits as i64;
    if cls == ValCls::Kw {
        n = i64::from(n as i32);
    }
    let neg = n < 0;
    let mag = if neg {
        (n as u64).wrapping_neg()
    } else {
        n as u64
    };
    let kind = if (mag & 0x000fff) == mag {
        if neg { ImmKind::Nlo12 } else { ImmKind::Plo12 }
    } else if (mag & 0xfff000) == mag {
        if neg { ImmKind::Nhi12 } else { ImmKind::Phi12 }
    } else if (mag & 0xffffff) == mag {
        if neg { ImmKind::Nlo24 } else { ImmKind::Plo24 }
    } else {
        ImmKind::Other
    };
    (kind, mag as i64)
}

fn fixarg(
    pr: &mut Ref,
    cls: Cls,
    phi: bool,
    buf: &mut InsBuf,
    fn_: &mut Fn,
    emit_ctx: &mut EmitContext,
    is_apple: bool,
) {
    match *pr {
        Ref::Con(cid) => {
            let c = fn_.cons[cid];
            if let Con::Addr { sym, offset } = c
                && (sym.kind.is_ext() || (is_apple && sym.kind.is_thr()))
            {
                let mut r1 = Ref::Tmp(fn_.new_tmp(Some("isel"), Cls::Kl));
                *pr = r1;
                if offset != 0 {
                    let r2 = Ref::Tmp(fn_.new_tmp(Some("isel"), Cls::Kl));
                    let off_con = Con::int(offset);
                    let (kind, mag) = classify_imm(&off_con, ValCls::Kl);
                    match kind {
                        ImmKind::Plo12 | ImmKind::Phi12 => {
                            let r3 = Ref::Con(fn_.get_con(mag));
                            buf.emit(Ins::new(Op::Add, ValCls::Kl, r1, r2, r3));
                        }
                        ImmKind::Nlo12 | ImmKind::Nhi12 => {
                            let r3 = Ref::Con(fn_.get_con(mag));
                            buf.emit(Ins::new(Op::Sub, ValCls::Kl, r1, r2, r3));
                        }
                        ImmKind::Plo24 | ImmKind::Nlo24 | ImmKind::Other => {
                            let r3 = Ref::Con(fn_.get_con(offset));
                            let idx = buf.emit_idx(Ins::new(Op::Add, ValCls::Kl, r1, r2, r3));
                            let mut a1 = buf[idx].arg[1];
                            fixarg(&mut a1, Cls::Kl, false, buf, fn_, emit_ctx, is_apple);
                            buf[idx].arg[1] = a1;
                        }
                    }
                    r1 = r2;
                }
                if is_apple && sym.kind.is_thr() {
                    buf.emit(Ins::new(
                        Op::Copy,
                        ValCls::Kl,
                        r1,
                        Ref::Tmp(TmpId(u32::from(R0))),
                        Ref::None,
                    ));
                    let r_fn = Ref::Tmp(fn_.new_tmp(Some("isel"), Cls::Kl));
                    let r_desc = Ref::Tmp(fn_.new_tmp(Some("isel"), Cls::Kl));
                    buf.emit(Ins::new(
                        Op::Call,
                        ValCls::Kw,
                        Ref::None,
                        r_fn,
                        Ref::Call(33),
                    ));
                    buf.emit(Ins::new(
                        Op::Copy,
                        ValCls::Kl,
                        Ref::Tmp(TmpId(u32::from(R0))),
                        r_desc,
                        Ref::None,
                    ));
                    buf.emit(Ins::new(Op::Load, ValCls::Kl, r_fn, r_desc, Ref::None));
                    r1 = r_desc;
                }
                let base_con = Ref::Con(fn_.new_con(Con::Addr { sym, offset: 0 }));
                buf.emit(Ins::new(Op::Copy, ValCls::Kl, r1, base_con, Ref::None));
                return;
            }
            if cls.kbase() == Some(0) && phi {
                return;
            }
            let vk = ValCls::try_from(cls).unwrap_or(ValCls::Kl);
            let r1 = Ref::Tmp(fn_.new_tmp(Some("isel"), vk.as_cls()));
            if vk.kbase() == 0 {
                buf.emit(Ins::new(Op::Copy, vk, r1, Ref::Con(cid), Ref::None));
            } else {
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
                let r2 = Ref::Tmp(fn_.new_tmp(Some("isel"), Cls::Kl));
                buf.emit(Ins::new(Op::Load, vk, r1, r2, Ref::None));
                buf.emit(Ins::new(Op::Copy, ValCls::Kl, r2, fp_con, Ref::None));
            }
            *pr = r1;
        }
        Ref::Tmp(tid) => {
            if let Some(slot) = fn_.tmps[tid].slot {
                let r1 = Ref::Tmp(fn_.new_tmp(Some("isel"), Cls::Kl));
                buf.emit(Ins::new(
                    Op::Addr,
                    ValCls::Kl,
                    r1,
                    Ref::Slot(slot),
                    Ref::None,
                ));
                *pr = r1;
            }
        }
        _ => {}
    }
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

fn selcmp(
    mut arg: [Ref; 2],
    cls: ValCls,
    buf: &mut InsBuf,
    fn_: &mut Fn,
    emit_ctx: &mut EmitContext,
    is_apple: bool,
) -> bool {
    if cls.kbase() == 1 {
        let idx = buf.emit_idx(Ins::new(Op::Afcmp, cls, Ref::None, arg[0], arg[1]));
        let mut a0 = buf[idx].arg[0];
        let mut a1 = buf[idx].arg[1];
        fixarg(&mut a0, cls.as_cls(), false, buf, fn_, emit_ctx, is_apple);
        fixarg(&mut a1, cls.as_cls(), false, buf, fn_, emit_ctx, is_apple);
        buf[idx].arg = [a0, a1];
        return false;
    }

    let swap = arg[0].as_con().is_some();
    if swap {
        arg.swap(0, 1);
    }

    let mut fix = true;
    let mut cmp_op = Op::Acmp;
    let mut rhs = arg[1];
    if let Some(cid) = rhs.as_con() {
        let (kind, mag) = classify_imm(&fn_.cons[cid], cls);
        match kind {
            ImmKind::Plo12 | ImmKind::Phi12 => {
                rhs = Ref::Con(fn_.get_con(mag));
                fix = false;
            }
            ImmKind::Nlo12 | ImmKind::Nhi12 => {
                cmp_op = Op::Acmn;
                rhs = Ref::Con(fn_.get_con(mag));
                fix = false;
            }
            ImmKind::Other | ImmKind::Plo24 | ImmKind::Nlo24 => {}
        }
    }

    let idx = buf.emit_idx(Ins::new(cmp_op, cls, Ref::None, arg[0], rhs));
    let mut a0 = buf[idx].arg[0];
    fixarg(&mut a0, cls.as_cls(), false, buf, fn_, emit_ctx, is_apple);
    buf[idx].arg[0] = a0;
    if fix {
        let mut a1 = buf[idx].arg[1];
        fixarg(&mut a1, cls.as_cls(), false, buf, fn_, emit_ctx, is_apple);
        buf[idx].arg[1] = a1;
    }
    swap
}

fn callable(r: Ref, fn_: &Fn) -> bool {
    match r {
        Ref::Tmp(_) => true,
        Ref::Con(cid) => matches!(fn_.cons[cid], Con::Addr { offset: 0, .. }),
        _ => false,
    }
}

fn sel(
    ins: Ins,
    buf: &mut InsBuf,
    fn_: &mut Fn,
    emit_ctx: &mut EmitContext,
    is_apple: bool,
) -> Result<(), CompileError> {
    if ins.op.is_alloc() {
        let idx = salloc(ins.to, ins.arg[0], buf, fn_)?;
        let mut a0 = buf[idx].arg[0];
        fixarg(&mut a0, Cls::Kl, false, buf, fn_, emit_ctx, is_apple);
        buf[idx].arg[0] = a0;
        return Ok(());
    }
    if let Some((ck, cc)) = ins.op.is_cmp() {
        let flag_idx = buf.emit_idx(Ins::new(Op::Flagieq, ins.cls, ins.to, Ref::None, Ref::None));
        let swapped = selcmp(ins.arg, ck, buf, fn_, emit_ctx, is_apple);
        let final_cc = if swapped { cc.swap() } else { cc };
        buf[flag_idx].op = Op::from_flag(final_cc);
        return Ok(());
    }
    if ins.op == Op::Call && callable(ins.arg[0], fn_) {
        buf.emit(ins);
        return Ok(());
    }
    if ins.op != Op::Nop {
        let c0 = ins.arg_cls(0);
        let c1 = ins.arg_cls(1);
        let idx = buf.emit_idx(ins);
        let mut a0 = buf[idx].arg[0];
        let mut a1 = buf[idx].arg[1];
        fixarg(&mut a0, c0, false, buf, fn_, emit_ctx, is_apple);
        fixarg(&mut a1, c1, false, buf, fn_, emit_ctx, is_apple);
        buf[idx].arg = [a0, a1];
    }
    Ok(())
}

fn seljmp(
    bid: BlkId,
    old_ins: &mut [Ins],
    buf: &mut InsBuf,
    fn_: &mut Fn,
    use_info: &UseInfo,
    emit_ctx: &mut EmitContext,
    is_apple: bool,
) -> Result<(), CompileError> {
    let jmp = fn_.blks[bid].jmp;
    match jmp.kind {
        JmpKind::Ret0 | JmpKind::Jmp | JmpKind::Hlt => return Ok(()),
        JmpKind::Jnz => {}
        other => {
            return Err(CompileError::Internal {
                pass: "arm64_isel",
                message: format!("unexpected jump {other:?} in arm64_isel"),
            });
        }
    }

    let r = jmp.arg;
    fn_.blks[bid].jmp.arg = Ref::None;

    let fused = r.as_tmp().and_then(|tid| {
        let ir_idx = old_ins.iter().rposition(|ins| ins.to == r)?;
        if use_info.nuse(tid) != 1 {
            return None;
        }
        let (ck, cc) = old_ins[ir_idx].op.is_cmp()?;
        Some((ir_idx, old_ins[ir_idx].arg, ck, cc))
    });

    if let Some((ir_idx, args, ck, cc)) = fused {
        let swapped = selcmp(args, ck, buf, fn_, emit_ctx, is_apple);
        let final_cc = if swapped { cc.swap() } else { cc };
        fn_.blks[bid].jmp.kind = JmpKind::from_flag(final_cc);
        old_ins[ir_idx] = Ins::nop();
    } else {
        selcmp([r, Ref::CON_Z], ValCls::Kw, buf, fn_, emit_ctx, is_apple);
        fn_.blks[bid].jmp.kind = JmpKind::Jfine;
    }

    Ok(())
}

/// Performs ARM64 instruction selection, fast static slot assignment, and jump/flag fusion (`arm64/isel.c:arm64_isel`).
pub fn arm64_isel(
    fn_: &mut Fn,
    use_info: &mut UseInfo,
    emit_ctx: &mut EmitContext,
    is_apple: bool,
    dbg: Option<&mut DebugSink<'_>>,
) -> Result<(), CompileError> {
    if fn_.blks.is_empty() {
        return Ok(());
    }

    let start = fn_.start;
    // Order Alloc4 -> Alloc8 -> Alloc16 so higher-aligned static slots align against frame top (`arm64/isel.c:285-298`).
    [(Op::Alloc4, 4u64), (Op::Alloc8, 8u64), (Op::Alloc16, 16u64)]
        .into_iter()
        .try_for_each(|(al_op, align_bytes)| -> Result<(), CompileError> {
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
                // `rounded <= MAX_ALLOC_BYTES` because `sz < MAX_ALLOC_BYTES` and `MAX_ALLOC_BYTES` is 16-byte aligned.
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
            succs.into_iter().flatten().for_each(|sb| {
                let nphis = fn_.blks[sb].phis.len();
                (0..nphis).for_each(|p_idx| {
                    let phi_cls = fn_.blks[sb].phis[p_idx].cls.as_cls();
                    let nargs = fn_.blks[sb].phis[p_idx].args.len();
                    (0..nargs).for_each(|a_idx| {
                        let (pred, mut arg) = fn_.blks[sb].phis[p_idx].args[a_idx];
                        if pred == bid {
                            fixarg(&mut arg, phi_cls, true, &mut buf, fn_, emit_ctx, is_apple);
                            fn_.blks[sb].phis[p_idx].args[a_idx].1 = arg;
                        }
                    });
                });
            });

            let mut old_ins = std::mem::take(&mut fn_.blks[bid].ins);
            seljmp(
                bid,
                &mut old_ins,
                &mut buf,
                fn_,
                use_info,
                emit_ctx,
                is_apple,
            )?;
            old_ins
                .into_iter()
                .rev()
                .try_for_each(|ins| sel(ins, &mut buf, fn_, emit_ctx, is_apple))?;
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
