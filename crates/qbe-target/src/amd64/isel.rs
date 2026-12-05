//! AMD64 instruction selection, fast slot allocation, and flag/cmov fusion (`amd64/isel.c`).

use qbe_ir::{
    AMD64_OP_TABLE, Addr, Align, BlkId, Cls, CmpF, CmpI, CmpKind, CompileError, Con, DebugFlags,
    DebugSink, EmitContext, Fn, Ins, InsBuf, JmpKind, MAX_ALLOC_BYTES, Op, Ref, SLOT_UNIT_BYTES,
    SecondaryMap, Sym, SymKind, TmpId, UseInfo, ValCls, print_fn,
};

use crate::amd64::addr_match::{DefNode, amatch, build_def_table};
use crate::amd64::reg::{RAX, RCX, RDI, RDX};

fn noimm(r: Ref, fn_: &Fn) -> Result<bool, CompileError> {
    let Some(cid) = r.as_con() else {
        return Ok(false);
    };
    match fn_.cons[cid] {
        Con::Addr { .. } => Ok(false),
        Con::Bits { bits, .. } => {
            let val = bits as i64;
            Ok(val < i64::from(i32::MIN) || val > i64::from(i32::MAX))
        }
        Con::Undef => Err(CompileError::Internal {
            pass: "amd64_isel",
            message: "invalid constant".into(),
        }),
    }
}

#[inline]
fn rslot(r: Ref, fn_: &Fn) -> Option<i32> {
    r.as_tmp().and_then(|tid| fn_.tmps[tid].slot)
}

#[inline]
fn hascon(r: Ref, fn_: &Fn) -> Option<Con> {
    match r {
        Ref::Con(cid) => Some(fn_.cons[cid]),
        Ref::Mem(mid) => Some(fn_.mems[mid].offset),
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn fixarg(
    pr: &mut Ref,
    k: Cls,
    ins: Option<Ins>,
    arg_idx: Option<usize>,
    buf: &mut InsBuf,
    fn_: &mut Fn,
    emit_ctx: &mut EmitContext,
    is_apple: bool,
) -> Result<(), CompileError> {
    let r0 = *pr;
    let mut r1 = r0;
    let slot = rslot(r0, fn_);
    let op = ins.map_or(Op::Copy, |i| i.op);

    if k.kbase() == Some(1)
        && let Some(cid) = r0.as_con()
    {
        let bits = match fn_.cons[cid] {
            Con::Bits { bits, .. } => bits,
            _ => 0,
        };
        let n = emit_ctx.stash_bits(bits, if k.is_wide() { 8 } else { 4 });
        // Quote local pool labels so Apple emission does not prepend `_`.
        let name = format!("\"{}fp{n}\"", emit_ctx.target.as_loc());
        let sym_id = emit_ctx.interner.intern(&name);
        let mem = Addr {
            offset: Con::Addr {
                sym: Sym {
                    kind: SymKind::Glo,
                    id: sym_id,
                },
                offset: 0,
            },
            base: Ref::None,
            index: Ref::None,
            scale: 0,
        };
        r1 = Ref::Mem(fn_.mems.push(mem));
    } else if op == Op::Call
        && arg_idx == Some(0)
        && let Some(cid) = r0.as_con()
        && !matches!(fn_.cons[cid], Con::Addr { .. })
    {
        r1 = Ref::Tmp(fn_.new_tmp(Some("isel"), Cls::Kl));
        buf.emit(Ins::new(Op::Copy, ValCls::Kl, r1, r0, Ref::None));
    } else if op != Op::Copy && k == Cls::Kl && noimm(r0, fn_)? {
        r1 = Ref::Tmp(fn_.new_tmp(Some("isel"), Cls::Kl));
        buf.emit(Ins::new(Op::Copy, ValCls::Kl, r1, r0, Ref::None));
    } else if let Some(s) = slot {
        r1 = Ref::Tmp(fn_.new_tmp(Some("isel"), Cls::Kl));
        buf.emit(Ins::new(Op::Addr, ValCls::Kl, r1, Ref::Slot(s), Ref::None));
    } else if op != Op::Call
        && let Some(Con::Addr { sym, offset }) = hascon(r0, fn_)
        && (sym.kind.is_ext() || (is_apple && sym.kind == SymKind::Thr))
    {
        r1 = Ref::Tmp(fn_.new_tmp(Some("isel"), Cls::Kl));
        let mut r2 = if offset != 0 {
            let r2 = Ref::Tmp(fn_.new_tmp(Some("isel"), Cls::Kl));
            let r3 = Ref::Con(fn_.get_con(offset));
            if offset < i64::from(i32::MIN) || offset > i64::from(i32::MAX) {
                let roff = Ref::Tmp(fn_.new_tmp(Some("isel"), Cls::Kl));
                buf.emit(Ins::new(Op::Add, ValCls::Kl, r1, r2, roff));
                buf.emit(Ins::new(Op::Copy, ValCls::Kl, roff, r3, Ref::None));
            } else {
                buf.emit(Ins::new(Op::Add, ValCls::Kl, r1, r2, r3));
            }
            r2
        } else {
            r1
        };
        if is_apple && sym.kind.is_thr() {
            buf.emit(Ins::new(
                Op::Copy,
                ValCls::Kl,
                r2,
                Ref::Tmp(TmpId(u32::from(RAX))),
                Ref::None,
            ));
            let r_desc = Ref::Tmp(fn_.new_tmp(Some("isel"), Cls::Kl));
            let r_fn = Ref::Tmp(fn_.new_tmp(Some("isel"), Cls::Kl));
            buf.emit(Ins::new(
                Op::Call,
                ValCls::Kw,
                Ref::None,
                r_fn,
                Ref::Call(17),
            ));
            buf.emit(Ins::new(
                Op::Copy,
                ValCls::Kl,
                Ref::Tmp(TmpId(u32::from(RDI))),
                r_desc,
                Ref::None,
            ));
            buf.emit(Ins::new(Op::Load, ValCls::Kl, r_fn, r_desc, Ref::None));
            r2 = r_desc;
        }
        let base_con = Ref::Con(fn_.new_con(Con::Addr { sym, offset: 0 }));
        buf.emit(Ins::new(Op::Addr, ValCls::Kl, r2, base_con, Ref::None));
        if let Some(mid) = r0.as_mem() {
            fn_.mems[mid].offset = Con::Undef;
            fn_.mems[mid].base = r1;
            r1 = r0;
        }
    } else if !(op.is_store() && arg_idx == Some(1))
        && !op.is_load()
        && op != Op::Call
        && let Some(cid) = r0.as_con()
        && matches!(fn_.cons[cid], Con::Addr { .. })
    {
        r1 = Ref::Tmp(fn_.new_tmp(Some("isel"), Cls::Kl));
        buf.emit(Ins::new(Op::Addr, ValCls::Kl, r1, r0, Ref::None));
    } else if let Some(mid) = r0.as_mem() {
        let m = fn_.mems[mid];
        if m.base.is_none() && matches!(m.offset, Con::Addr { .. }) {
            let addr_tmp = Ref::Tmp(fn_.new_tmp(Some("isel"), Cls::Kl));
            let off_con = Ref::Con(fn_.new_con(m.offset));
            buf.emit(Ins::new(Op::Addr, ValCls::Kl, addr_tmp, off_con, Ref::None));
            fn_.mems[mid].offset = Con::Undef;
            fn_.mems[mid].base = addr_tmp;
        }
    } else if op.is_xsel() && r0.as_con().is_some() {
        let vk = ins.map_or(ValCls::Kw, |i| i.cls);
        r1 = Ref::Tmp(fn_.new_tmp(Some("isel"), vk.as_cls()));
        buf.emit(Ins::new(Op::Copy, vk, r1, r0, Ref::None));
    }

    *pr = r1;
    Ok(())
}

fn seladdr(r: &mut Ref, defs: &SecondaryMap<TmpId, DefNode>, fn_: &mut Fn, uses: &mut UseInfo) {
    let r0 = *r;
    if r0.as_tmp().is_none() {
        return;
    }
    let mut a = Addr::default();
    if !amatch(&mut a, defs, r0, fn_) {
        return;
    }
    // Unconditional `$sym(%r0, %r1, M)` rewrite across all amd64 targets (`amd64/isel.c:194-208`).
    if !a.base.is_none() && matches!(a.offset, Con::Addr { .. }) {
        if !a.index.is_none() || a.base.as_tmp().is_none() {
            return;
        }
        a.index = a.base;
        a.scale = 1;
        a.base = Ref::None;
    }
    uses.chuse(r0, -1);
    let mid = fn_.mems.push(a);
    uses.chuse(a.base, 1);
    uses.chuse(a.index, 1);
    *r = Ref::Mem(mid);
}

#[inline]
fn cmpswap(arg: [Ref; 2], cmp: CmpKind) -> bool {
    match cmp {
        CmpKind::Flt(CmpF::Flt | CmpF::Fle) => true,
        CmpKind::Flt(CmpF::Fgt | CmpF::Fge) => false,
        _ => arg[0].as_con().is_some(),
    }
}

fn selcmp(
    mut arg: [Ref; 2],
    k: ValCls,
    swap: bool,
    buf: &mut InsBuf,
    fn_: &mut Fn,
    emit_ctx: &mut EmitContext,
    is_apple: bool,
) -> Result<(), CompileError> {
    if swap {
        arg.swap(0, 1);
    }
    let icmp_idx = buf.emit_idx(Ins::new(Op::Xcmp, k, Ref::None, arg[1], arg[0]));
    if arg[0].as_con().is_some() {
        let tmp = Ref::Tmp(fn_.new_tmp(Some("isel"), k.as_cls()));
        buf[icmp_idx].arg[1] = tmp;
        let cpy_idx = buf.emit_idx(Ins::new(Op::Copy, k, tmp, arg[0], Ref::None));
        let cpy_snap = buf[cpy_idx];
        let mut a0 = cpy_snap.arg[0];
        fixarg(
            &mut a0,
            k.as_cls(),
            Some(cpy_snap),
            Some(0),
            buf,
            fn_,
            emit_ctx,
            is_apple,
        )?;
        buf[cpy_idx].arg[0] = a0;
    }
    let icmp_snap = buf[icmp_idx];
    let mut a0 = icmp_snap.arg[0];
    let mut a1 = icmp_snap.arg[1];
    fixarg(
        &mut a0,
        k.as_cls(),
        Some(icmp_snap),
        Some(0),
        buf,
        fn_,
        emit_ctx,
        is_apple,
    )?;
    fixarg(
        &mut a1,
        k.as_cls(),
        Some(icmp_snap),
        Some(1),
        buf,
        fn_,
        emit_ctx,
        is_apple,
    )?;
    buf[icmp_idx].arg = [a0, a1];
    Ok(())
}

fn salloc(rt: Ref, rs: Ref, buf: &mut InsBuf, fn_: &mut Fn) -> Result<(), CompileError> {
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
        buf.emit(Ins::new(Op::Salloc, ValCls::Kl, rt, c_aligned, Ref::None));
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
        buf.emit(Ins::new(Op::Salloc, ValCls::Kl, rt, r0, Ref::None));
        let cm16 = Ref::Con(fn_.get_con(-16));
        let c15 = Ref::Con(fn_.get_con(15));
        buf.emit(Ins::new(Op::And, ValCls::Kl, r0, r1, cm16));
        buf.emit(Ins::new(Op::Add, ValCls::Kl, r1, rs, c15));
    }
    Ok(())
}

fn emit_general(
    ins: Ins,
    buf: &mut InsBuf,
    fn_: &mut Fn,
    emit_ctx: &mut EmitContext,
    is_apple: bool,
) -> Result<(), CompileError> {
    let c0 = ins.arg_cls(0);
    let c1 = ins.arg_cls(1);
    let idx = buf.emit_idx(ins);
    let snap = buf[idx];
    let mut a0 = snap.arg[0];
    let mut a1 = snap.arg[1];
    fixarg(
        &mut a0,
        c0,
        Some(snap),
        Some(0),
        buf,
        fn_,
        emit_ctx,
        is_apple,
    )?;
    fixarg(
        &mut a1,
        c1,
        Some(snap),
        Some(1),
        buf,
        fn_,
        emit_ctx,
        is_apple,
    )?;
    buf[idx].arg = [a0, a1];
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn sel(
    mut ins: Ins,
    defs: &SecondaryMap<TmpId, DefNode>,
    buf: &mut InsBuf,
    fn_: &mut Fn,
    uses: &mut UseInfo,
    emit_ctx: &mut EmitContext,
    is_apple: bool,
) -> Result<(), CompileError> {
    if let Some(to_tid) = ins.to.as_tmp()
        && !ins.to.is_reg()
        && !ins.arg[0].is_reg()
        && !ins.arg[1].is_reg()
        && uses.nuse(to_tid) == 0
    {
        uses.chuse(ins.arg[0], -1);
        uses.chuse(ins.arg[1], -1);
        return Ok(());
    }

    let start_len = buf.len();
    let k = ins.cls;
    match ins.op {
        Op::Div | Op::Rem | Op::Udiv | Op::Urem => {
            if k.kbase() == 1 {
                emit_general(ins, buf, fn_, emit_ctx, is_apple)?;
            } else {
                let (r0, r1) = if matches!(ins.op, Op::Div | Op::Udiv) {
                    (
                        Ref::Tmp(TmpId(u32::from(RAX))),
                        Ref::Tmp(TmpId(u32::from(RDX))),
                    )
                } else {
                    (
                        Ref::Tmp(TmpId(u32::from(RDX))),
                        Ref::Tmp(TmpId(u32::from(RAX))),
                    )
                };
                buf.emit(Ins::new(Op::Copy, k, ins.to, r0, Ref::None));
                buf.emit(Ins::new(Op::Copy, k, Ref::None, r1, Ref::None));
                let divisor = if ins.arg[1].as_con().is_some() {
                    Ref::Tmp(fn_.new_tmp(Some("isel"), k.as_cls()))
                } else {
                    ins.arg[1]
                };
                if let Some(tid) = divisor.as_tmp()
                    && fn_.tmps[tid].slot.is_some()
                {
                    return Err(CompileError::InvalidInput {
                        context: fn_.name.clone(),
                        message: format!(
                            "unlikely argument %{} in {}",
                            fn_.tmps[tid].name,
                            ins.op.name()
                        ),
                    });
                }
                if matches!(ins.op, Op::Div | Op::Rem) {
                    buf.emit(Ins::new(Op::Xidiv, k, Ref::None, divisor, Ref::None));
                    buf.emit(Ins::new(
                        Op::Sign,
                        k,
                        Ref::Tmp(TmpId(u32::from(RDX))),
                        Ref::Tmp(TmpId(u32::from(RAX))),
                        Ref::None,
                    ));
                } else {
                    buf.emit(Ins::new(Op::Xdiv, k, Ref::None, divisor, Ref::None));
                    buf.emit(Ins::new(
                        Op::Copy,
                        k,
                        Ref::Tmp(TmpId(u32::from(RDX))),
                        Ref::CON_Z,
                        Ref::None,
                    ));
                }
                let cpy_idx = buf.emit_idx(Ins::new(
                    Op::Copy,
                    k,
                    Ref::Tmp(TmpId(u32::from(RAX))),
                    ins.arg[0],
                    Ref::None,
                ));
                let cpy_snap = buf[cpy_idx];
                let mut a0 = cpy_snap.arg[0];
                fixarg(
                    &mut a0,
                    k.as_cls(),
                    Some(cpy_snap),
                    Some(0),
                    buf,
                    fn_,
                    emit_ctx,
                    is_apple,
                )?;
                buf[cpy_idx].arg[0] = a0;
                if ins.arg[1].as_con().is_some() {
                    buf.emit(Ins::new(Op::Copy, k, divisor, ins.arg[1], Ref::None));
                }
            }
        }
        Op::Sar | Op::Shr | Op::Shl => {
            if ins.arg[1].as_con().is_some() {
                emit_general(ins, buf, fn_, emit_ctx, is_apple)?;
            } else {
                let r0 = ins.arg[1];
                if let Some(tid) = r0.as_tmp()
                    && fn_.tmps[tid].slot.is_some()
                {
                    return Err(CompileError::InvalidInput {
                        context: fn_.name.clone(),
                        message: format!(
                            "unlikely argument %{} in {}",
                            fn_.tmps[tid].name,
                            ins.op.name()
                        ),
                    });
                }
                ins.arg[1] = Ref::Tmp(TmpId(u32::from(RCX)));
                buf.emit(Ins::new(
                    Op::Copy,
                    ValCls::Kw,
                    Ref::None,
                    Ref::Tmp(TmpId(u32::from(RCX))),
                    Ref::None,
                ));
                let c0 = ins.arg_cls(0);
                let sh_idx = buf.emit_idx(ins);
                buf.emit(Ins::new(
                    Op::Copy,
                    ValCls::Kw,
                    Ref::Tmp(TmpId(u32::from(RCX))),
                    r0,
                    Ref::None,
                ));
                let sh_snap = buf[sh_idx];
                let mut a0 = sh_snap.arg[0];
                fixarg(
                    &mut a0,
                    c0,
                    Some(sh_snap),
                    Some(0),
                    buf,
                    fn_,
                    emit_ctx,
                    is_apple,
                )?;
                buf[sh_idx].arg[0] = a0;
            }
        }
        Op::Uwtof => {
            let r0 = Ref::Tmp(fn_.new_tmp(Some("utof"), Cls::Kl));
            buf.emit(Ins::new(Op::Sltof, k, ins.to, r0, Ref::None));
            let ext_idx = buf.emit_idx(Ins::new(Op::Extuw, ValCls::Kl, r0, ins.arg[0], Ref::None));
            let ext_snap = buf[ext_idx];
            let mut a0 = ext_snap.arg[0];
            fixarg(
                &mut a0,
                Cls::Kw,
                Some(ext_snap),
                Some(0),
                buf,
                fn_,
                emit_ctx,
                is_apple,
            )?;
            buf[ext_idx].arg[0] = a0;
        }
        Op::Ultof => {
            let r0 = Ref::Tmp(fn_.new_tmp(Some("utof"), k.as_cls()));
            let (kc, sh) = if k == ValCls::Ks {
                (ValCls::Kw, 23i64)
            } else {
                (ValCls::Kl, 52i64)
            };
            let t0 = Ref::Tmp(fn_.new_tmp(Some("utof"), Cls::Kl));
            let t1 = Ref::Tmp(fn_.new_tmp(Some("utof"), Cls::Kl));
            let t2 = Ref::Tmp(fn_.new_tmp(Some("utof"), Cls::Kl));
            let t3 = Ref::Tmp(fn_.new_tmp(Some("utof"), Cls::Kl));
            let t4 = Ref::Tmp(fn_.new_tmp(Some("utof"), kc.as_cls()));
            let t5 = Ref::Tmp(fn_.new_tmp(Some("utof"), kc.as_cls()));
            let t6 = Ref::Tmp(fn_.new_tmp(Some("utof"), kc.as_cls()));

            let c_sh = Ref::Con(fn_.get_con(sh));
            let c_63 = Ref::Con(fn_.get_con(63));
            let c_1 = Ref::Con(fn_.get_con(1));

            buf.emit(Ins::new(Op::Cast, k, ins.to, t6, Ref::None));
            buf.emit(Ins::new(Op::Add, kc, t6, t4, t5));
            buf.emit(Ins::new(Op::Shl, kc, t5, t1, c_sh));
            buf.emit(Ins::new(Op::Cast, kc, t4, r0, Ref::None));
            buf.emit(Ins::new(Op::Sltof, k, r0, t3, Ref::None));
            buf.emit(Ins::new(Op::Or, ValCls::Kl, t3, t0, t2));
            sel(
                Ins::new(Op::Shr, ValCls::Kl, t2, ins.arg[0], t1),
                defs,
                buf,
                fn_,
                uses,
                emit_ctx,
                is_apple,
            )?;
            let shr_idx = buf.emit_idx(Ins::new(Op::Shr, ValCls::Kl, t1, ins.arg[0], c_63));
            let shr_snap = buf[shr_idx];
            let mut a0 = shr_snap.arg[0];
            fixarg(
                &mut a0,
                Cls::Kl,
                Some(shr_snap),
                Some(0),
                buf,
                fn_,
                emit_ctx,
                is_apple,
            )?;
            buf[shr_idx].arg[0] = a0;

            let and_idx = buf.emit_idx(Ins::new(Op::And, ValCls::Kl, t0, ins.arg[0], c_1));
            let and_snap = buf[and_idx];
            let mut a0 = and_snap.arg[0];
            fixarg(
                &mut a0,
                Cls::Kl,
                Some(and_snap),
                Some(0),
                buf,
                fn_,
                emit_ctx,
                is_apple,
            )?;
            buf[and_idx].arg[0] = a0;
        }
        Op::Stoui | Op::Dtoui => {
            let (cvt_op, kc, magic_bits) = if ins.op == Op::Stoui {
                (Op::Stosi, ValCls::Ks, 0xdf00_0000u64 as i64)
            } else {
                (Op::Dtosi, ValCls::Kd, 0xc3e0_0000_0000_0000u64 as i64)
            };
            if k == ValCls::Kw {
                let r0 = Ref::Tmp(fn_.new_tmp(Some("ftou"), Cls::Kl));
                buf.emit(Ins::new(Op::Copy, ValCls::Kw, ins.to, r0, Ref::None));
                ins.op = cvt_op;
                ins.cls = ValCls::Kl;
                ins.to = r0;
                emit_general(ins, buf, fn_, emit_ctx, is_apple)?;
            } else {
                let magic = Ref::Con(fn_.get_con(magic_bits));
                let r0 = Ref::Tmp(fn_.new_tmp(Some("ftou"), kc.as_cls()));
                let t0 = Ref::Tmp(fn_.new_tmp(Some("ftou"), Cls::Kl));
                let t1 = Ref::Tmp(fn_.new_tmp(Some("ftou"), Cls::Kl));
                let t2 = Ref::Tmp(fn_.new_tmp(Some("ftou"), Cls::Kl));
                let t3 = Ref::Tmp(fn_.new_tmp(Some("ftou"), Cls::Kl));
                let c_63 = Ref::Con(fn_.get_con(63));

                buf.emit(Ins::new(Op::Or, ValCls::Kl, ins.to, t0, t3));
                buf.emit(Ins::new(Op::And, ValCls::Kl, t3, t2, t1));
                buf.emit(Ins::new(cvt_op, ValCls::Kl, t2, r0, Ref::None));

                let add_idx = buf.emit_idx(Ins::new(Op::Add, kc, r0, magic, ins.arg[0]));
                let add_snap = buf[add_idx];
                let mut a0 = add_snap.arg[0];
                let mut a1 = add_snap.arg[1];
                fixarg(
                    &mut a0,
                    kc.as_cls(),
                    Some(add_snap),
                    Some(0),
                    buf,
                    fn_,
                    emit_ctx,
                    is_apple,
                )?;
                fixarg(
                    &mut a1,
                    kc.as_cls(),
                    Some(add_snap),
                    Some(1),
                    buf,
                    fn_,
                    emit_ctx,
                    is_apple,
                )?;
                buf[add_idx].arg = [a0, a1];

                buf.emit(Ins::new(Op::Sar, ValCls::Kl, t1, t0, c_63));

                let cvt_idx = buf.emit_idx(Ins::new(cvt_op, ValCls::Kl, t0, ins.arg[0], Ref::None));
                let cvt_snap = buf[cvt_idx];
                let mut a0 = cvt_snap.arg[0];
                fixarg(
                    &mut a0,
                    kc.as_cls(),
                    Some(cvt_snap),
                    Some(0),
                    buf,
                    fn_,
                    emit_ctx,
                    is_apple,
                )?;
                buf[cvt_idx].arg[0] = a0;
            }
        }
        Op::Nop => {}
        Op::Stored | Op::Stores | Op::Storel | Op::Storew | Op::Storeh | Op::Storeb => {
            if ins.arg[0].as_con().is_some() {
                if ins.op == Op::Stored {
                    ins.op = Op::Storel;
                } else if ins.op == Op::Stores {
                    ins.op = Op::Storew;
                }
            }
            seladdr(&mut ins.arg[1], defs, fn_, uses);
            emit_general(ins, buf, fn_, emit_ctx, is_apple)?;
        }
        op if op.is_load() => {
            seladdr(&mut ins.arg[0], defs, fn_, uses);
            emit_general(ins, buf, fn_, emit_ctx, is_apple)?;
        }
        Op::Dbgloc
        | Op::Call
        | Op::Salloc
        | Op::Copy
        | Op::Add
        | Op::Sub
        | Op::Neg
        | Op::Mul
        | Op::And
        | Op::Or
        | Op::Xor
        | Op::Xtest
        | Op::Stosi
        | Op::Dtosi
        | Op::Swtof
        | Op::Sltof
        | Op::Exts
        | Op::Truncd
        | Op::Cast => {
            emit_general(ins, buf, fn_, emit_ctx, is_apple)?;
        }
        op if op.is_ext() || op.is_xsel() => {
            emit_general(ins, buf, fn_, emit_ctx, is_apple)?;
        }
        Op::Alloc4 | Op::Alloc8 | Op::Alloc16 => {
            salloc(ins.to, ins.arg[0], buf, fn_)?;
        }
        op if op.is_cmp().is_some() => {
            let (kc, mut cmp) = op.is_cmp().expect("checked is_cmp");
            match cmp {
                CmpKind::Flt(CmpF::Feq) => {
                    let r0 = Ref::Tmp(fn_.new_tmp(Some("isel"), Cls::Kw));
                    let r1 = Ref::Tmp(fn_.new_tmp(Some("isel"), Cls::Kw));
                    buf.emit(Ins::new(Op::And, ValCls::Kw, ins.to, r0, r1));
                    buf.emit(Ins::new(Op::Flagfo, k, r1, Ref::None, Ref::None));
                    ins.to = r0;
                }
                CmpKind::Flt(CmpF::Fne) => {
                    let r0 = Ref::Tmp(fn_.new_tmp(Some("isel"), Cls::Kw));
                    let r1 = Ref::Tmp(fn_.new_tmp(Some("isel"), Cls::Kw));
                    buf.emit(Ins::new(Op::Or, ValCls::Kw, ins.to, r0, r1));
                    buf.emit(Ins::new(Op::Flagfuo, k, r1, Ref::None, Ref::None));
                    ins.to = r0;
                }
                _ => {}
            }
            let swap = cmpswap(ins.arg, cmp);
            if swap {
                cmp = cmp.swap();
            }
            buf.emit(Ins::new(
                Op::from_flag(cmp),
                k,
                ins.to,
                Ref::None,
                Ref::None,
            ));
            selcmp(ins.arg, kc, swap, buf, fn_, emit_ctx, is_apple)?;
        }
        other => {
            return Err(CompileError::Internal {
                pass: "amd64_isel",
                message: format!("unknown instruction {}", other.name()),
            });
        }
    }

    (start_len..buf.len()).for_each(|idx| {
        debug_assert!(rslot(buf[idx].arg[0], fn_).is_none());
        debug_assert!(rslot(buf[idx].arg[1], fn_).is_none());
    });

    Ok(())
}

fn flagi(ins: &[Ins], end: usize) -> Option<usize> {
    ins[..end]
        .iter()
        .enumerate()
        .rev()
        .find(|(_, i)| {
            let info = AMD64_OP_TABLE[i.op as usize];
            info.zflag || !info.lflag
        })
        .and_then(|(idx, i)| AMD64_OP_TABLE[i.op as usize].zflag.then_some(idx))
}

#[allow(clippy::too_many_arguments)]
fn selsel(
    end_idx: usize,
    old_ins: &mut [Ins],
    defs: &SecondaryMap<TmpId, DefNode>,
    buf: &mut InsBuf,
    fn_: &mut Fn,
    uses: &mut UseInfo,
    emit_ctx: &mut EmitContext,
    is_apple: bool,
) -> Result<(), CompileError> {
    let sel0_idx = old_ins[..=end_idx]
        .iter()
        .rposition(|i| i.op != Op::Sel1)
        .filter(|&idx| old_ins[idx].op == Op::Sel0)
        .ok_or_else(|| CompileError::Internal {
            pass: "amd64_isel",
            message: "sel1 missing preceding sel0".into(),
        })?;

    let r = old_ins[sel0_idx].arg[0];
    let tid = r.as_tmp().ok_or_else(|| CompileError::Internal {
        pass: "amd64_isel",
        message: "sel0 condition must be a temporary".into(),
    })?;

    let fi_idx = flagi(old_ins, sel0_idx);
    let mut cr = [Ref::None, Ref::None];
    let mut gencmp = false;
    let mut gencpy = false;
    let mut swap = false;
    let mut k = ValCls::Kw;
    let mut c = CmpKind::Int(CmpI::Ine);

    if fi_idx.is_none_or(|idx| old_ins[idx].to != r) {
        gencmp = true;
        cr = [r, Ref::CON_Z];
    } else if let Some(idx) = fi_idx {
        if let Some((ck, mut cc)) = old_ins[idx].op.is_cmp() {
            if matches!(cc, CmpKind::Flt(CmpF::Feq | CmpF::Fne)) {
                c = CmpKind::Int(CmpI::Ine);
                if uses.nuse(tid) == 1 {
                    gencpy = true;
                }
            } else {
                swap = cmpswap(old_ins[idx].arg, cc);
                if swap {
                    cc = cc.swap();
                }
                c = cc;
                k = ck;
                if uses.nuse(tid) == 1 {
                    gencmp = true;
                    cr = old_ins[idx].arg;
                    old_ins[idx] = Ins::nop();
                }
            }
        } else if old_ins[idx].op == Op::And
            && uses.nuse(tid) == 1
            && (old_ins[idx].arg[0].as_tmp().is_some() || old_ins[idx].arg[1].as_tmp().is_some())
        {
            old_ins[idx].op = Op::Xtest;
            old_ins[idx].to = Ref::None;
            if old_ins[idx].arg[1].as_con().is_some() {
                old_ins[idx].arg.swap(0, 1);
            }
        } else if uses.nuse(tid) == 1 {
            gencpy = true;
        }
    }

    ((sel0_idx + 1)..=end_idx)
        .rev()
        .try_for_each(|idx| -> Result<(), CompileError> {
            let mut sel1 = old_ins[idx];
            sel1.op = Op::from_xsel(c);
            sel(sel1, defs, buf, fn_, uses, emit_ctx, is_apple)
        })?;

    debug_assert!(!gencmp || !gencpy);
    if gencmp {
        selcmp(cr, k, swap, buf, fn_, emit_ctx, is_apple)?;
    }
    if gencpy {
        buf.emit(Ins::new(Op::Copy, ValCls::Kw, Ref::None, r, Ref::None));
    }
    // Clear the consumed group so the reverse block scan skips sel0..=end_idx cleanly.
    old_ins[sel0_idx..=end_idx].fill(Ins::nop());
    Ok(())
}

fn seljmp(
    bid: BlkId,
    old_ins: &mut [Ins],
    buf: &mut InsBuf,
    fn_: &mut Fn,
    uses: &mut UseInfo,
    emit_ctx: &mut EmitContext,
    is_apple: bool,
) -> Result<(), CompileError> {
    let jmp = fn_.blks[bid].jmp;
    match jmp.kind {
        JmpKind::Ret0 | JmpKind::Jmp | JmpKind::Hlt => return Ok(()),
        JmpKind::Jnz => {}
        other => {
            return Err(CompileError::Internal {
                pass: "amd64_isel",
                message: format!("unexpected jump {other:?} in amd64_isel"),
            });
        }
    }

    let r = jmp.arg;
    fn_.blks[bid].jmp.arg = Ref::None;
    let tid = r.as_tmp().ok_or_else(|| CompileError::Internal {
        pass: "amd64_isel",
        message: "jnz argument must be a temporary".into(),
    })?;

    if fn_.blks[bid].s1 == fn_.blks[bid].s2 {
        uses.chuse(r, -1);
        fn_.blks[bid].jmp.kind = JmpKind::Jmp;
        fn_.blks[bid].s2 = None;
        return Ok(());
    }

    let fi_idx = flagi(old_ins, old_ins.len());
    if fi_idx.is_none_or(|idx| old_ins[idx].to != r) {
        selcmp(
            [r, Ref::CON_Z],
            ValCls::Kw,
            false,
            buf,
            fn_,
            emit_ctx,
            is_apple,
        )?;
        fn_.blks[bid].jmp.kind = JmpKind::Jfine;
    } else if let Some(idx) = fi_idx {
        if let Some((k, mut c)) = old_ins[idx].op.is_cmp()
            && !matches!(c, CmpKind::Flt(CmpF::Feq | CmpF::Fne))
        {
            let swap = cmpswap(old_ins[idx].arg, c);
            if swap {
                c = c.swap();
            }
            if uses.nuse(tid) == 1 {
                selcmp(old_ins[idx].arg, k, swap, buf, fn_, emit_ctx, is_apple)?;
                old_ins[idx] = Ins::nop();
            }
            fn_.blks[bid].jmp.kind = JmpKind::from_flag(c);
        } else if old_ins[idx].op == Op::And
            && uses.nuse(tid) == 1
            && (old_ins[idx].arg[0].as_tmp().is_some() || old_ins[idx].arg[1].as_tmp().is_some())
        {
            old_ins[idx].op = Op::Xtest;
            old_ins[idx].to = Ref::None;
            if old_ins[idx].arg[1].as_con().is_some() {
                old_ins[idx].arg.swap(0, 1);
            }
            fn_.blks[bid].jmp.kind = JmpKind::Jfine;
        } else {
            if uses.nuse(tid) == 1 {
                buf.emit(Ins::new(Op::Copy, ValCls::Kw, Ref::None, r, Ref::None));
            }
            fn_.blks[bid].jmp.kind = JmpKind::Jfine;
        }
    }

    Ok(())
}

/// Performs AMD64 instruction selection, fast slot assignment, address matching, and flag fusion (`amd64/isel.c:amd64_isel`).
pub fn amd64_isel(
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
            fn_.salign = align;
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
                                fixarg(
                                    &mut arg, phi_cls, None, None, &mut buf, fn_, emit_ctx,
                                    is_apple,
                                )?;
                                fn_.blks[sb].phis[p_idx].args[a_idx].1 = arg;
                            }
                            Ok(())
                        })
                    })
                })?;

            let mut old_ins = std::mem::take(&mut fn_.blks[bid].ins);
            let defs = build_def_table(&old_ins, fn_.tmps.len());
            seljmp(
                bid,
                &mut old_ins,
                &mut buf,
                fn_,
                use_info,
                emit_ctx,
                is_apple,
            )?;
            (0..old_ins.len())
                .rev()
                .try_for_each(|idx| -> Result<(), CompileError> {
                    let ins = old_ins[idx];
                    match ins.op {
                        Op::Nop => Ok(()),
                        Op::Sel1 => selsel(
                            idx,
                            &mut old_ins,
                            &defs,
                            &mut buf,
                            fn_,
                            use_info,
                            emit_ctx,
                            is_apple,
                        ),
                        Op::Sel0 => Err(CompileError::Internal {
                            pass: "amd64_isel",
                            message: "orphaned sel0 without sel1".into(),
                        }),
                        _ => sel(ins, &defs, &mut buf, fn_, use_info, emit_ctx, is_apple),
                    }
                })?;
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
