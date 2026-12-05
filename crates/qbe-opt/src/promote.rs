//! Uniform non-escaping stack-slot promotion to multi-definition temporaries (`mem.c:promote`).

use qbe_ir::{
    CfgInfo, CompileError, DebugCtx, DebugFlags, Fn, Ins, Op, Ref, UseInfo, UseSite, ValCls,
    print_fn,
};

fn load_to_ext(op: Op) -> Op {
    match op {
        Op::Loadsb => Op::Extsb,
        Op::Loadub => Op::Extub,
        Op::Loadsh => Op::Extsh,
        Op::Loaduh => Op::Extuh,
        Op::Loadsw => Op::Extsw,
        Op::Loaduw => Op::Extuw,
        other => other,
    }
}

/// Promotes uniform non-escaping `start`-block stack allocations into temporaries (`mem.c:promote`).
pub fn promote(
    fn_: &mut Fn,
    _cfg: &CfgInfo,
    uses: &UseInfo,
    dbg: Option<&mut DebugCtx<'_>>,
) -> Result<(), CompileError> {
    if fn_.blks.is_empty() {
        return Ok(());
    }

    let start = fn_.start;
    let start_nins = fn_.blks[start].ins.len();

    (0..start_nins).try_for_each(|ins_idx| -> Result<(), CompileError> {
        let alloc_ins = fn_.blks[start].ins[ins_idx];
        if !alloc_ins.op.is_alloc() {
            return Ok(());
        }
        let Some(tmp_id) = alloc_ins.to.as_tmp() else {
            return Ok(());
        };
        if uses.ndef(tmp_id) != 1 {
            return Ok(());
        }
        let use_list = uses
            .tmps
            .get(tmp_id)
            .map_or(&[][..], |entry| entry.uses.as_slice());

        let mut size: Option<u8> = None;
        let mut store_cls: Option<ValCls> = None;

        let promotable = use_list.iter().all(|&site| {
            let UseSite::Ins(ubid, uidx) = site else {
                return false;
            };
            let l = fn_.blks[ubid].ins[uidx.as_usize()];
            if l.op.is_load() && l.arg[0] == alloc_ins.to {
                let Some(lsz) = l.load_size() else {
                    return false;
                };
                if size.is_none() || size == Some(lsz) {
                    size = Some(lsz);
                    return true;
                }
                return false;
            }
            if l.op.is_store() && l.arg[1] == alloc_ins.to && l.arg[0] != alloc_ins.to {
                let Some(ssz) = l.store_size() else {
                    return false;
                };
                let Ok(sk) = ValCls::try_from(l.op.arg_cls(0, ValCls::Kw)) else {
                    return false;
                };
                if (size.is_none() || size == Some(ssz))
                    && (store_cls.is_none() || store_cls == Some(sk))
                {
                    size = Some(ssz);
                    store_cls = Some(sk);
                    return true;
                }
                return false;
            }
            false
        });

        if !promotable {
            return Ok(());
        }

        // Reject invalid cross-width `stores` + `=l loadsw/loaduw` combinations before mutating IR.
        if let Some(k) = store_cls {
            let has_cross_width_fp_load = use_list.iter().any(|&site| {
                if let UseSite::Ins(ubid, uidx) = site {
                    let l = fn_.blks[ubid].ins[uidx.as_usize()];
                    matches!(l.op, Op::Loadsw | Op::Loaduw)
                        && l.cls == ValCls::Kl
                        && k == ValCls::Ks
                } else {
                    false
                }
            });
            if has_cross_width_fp_load {
                return Ok(());
            }
        }

        // Validate read-without-store before erasing the alloc instruction (`mem.c:62-64`).
        let has_load = use_list.iter().any(|&site| {
            matches!(site, UseSite::Ins(ubid, uidx) if !fn_.blks[ubid].ins[uidx.as_usize()].op.is_store())
        });
        if has_load && store_cls.is_none() {
            return Err(CompileError::InvalidInput {
                context: fn_.name.clone(),
                message: format!("slot %{} is read but never stored to", fn_.tmps[tmp_id].name),
            });
        }

        fn_.blks[start].ins[ins_idx] = Ins::nop();
        use_list.iter().copied().try_for_each(|site| -> Result<(), CompileError> {
            let UseSite::Ins(ubid, uidx) = site else {
                return Ok(());
            };
            let k = store_cls.ok_or_else(|| CompileError::InvalidInput {
                context: fn_.name.clone(),
                message: format!("slot %{} is read but never stored to", fn_.tmps[tmp_id].name),
            })?;
            let l = &mut fn_.blks[ubid].ins[uidx.as_usize()];
            if l.op.is_store() {
                l.cls = k;
                l.op = Op::Copy;
                l.to = l.arg[1];
                l.arg[1] = Ref::None;
            } else {
                l.op = match l.op {
                    Op::Loadsw | Op::Loaduw => {
                        if k == ValCls::Kl || l.cls == ValCls::Kl {
                            load_to_ext(l.op)
                        } else if k.kbase() != l.cls.kbase() {
                            Op::Cast
                        } else {
                            Op::Copy
                        }
                    }
                    Op::Load => {
                        if k.kbase() != l.cls.kbase() {
                            Op::Cast
                        } else {
                            Op::Copy
                        }
                    }
                    other => load_to_ext(other),
                };
            }
            Ok(())
        })
    })?;

    if let Some(ctx) = dbg
        && ctx.is_enabled(DebugFlags::M)
    {
        let _ = writeln!(ctx.out, "\n> After slot promotion:");
        let _ = print_fn(fn_, ctx.interner, ctx.out);
    }

    Ok(())
}
