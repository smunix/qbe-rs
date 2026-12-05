//! Def/use indexing, pruned SSA construction, and SSA invariant verification (`ssa.c`).

use qbe_ir::{
    BitSet, BlkId, CfgInfo, Cls, CompileError, DebugCtx, DebugFlags, DomInfo, Fn, Idx, IndexVec,
    InsIdx, LiveInfo, Op, Phi, PhiIdx, Ref, SecondaryMap, TMP0, TargetSpec, Tmp, TmpId, UseInfo,
    UseSite, ValCls, Width, print_fn,
};

use crate::cfg::{dom, filldom, fillfron, sdom};

/// Finds the canonical representative of `t`'s phi congruence class with path compression (`util.c:phicls`).
pub fn phicls(t: TmpId, tmps: &mut IndexVec<TmpId, Tmp>) -> TmpId {
    let parent = tmps[t].phi_cls;
    if parent == TmpId(0) {
        return t;
    }
    let root = phicls(parent, tmps);
    tmps[t].phi_cls = root;
    root
}

const fn width_from_offset(offset: u8) -> Width {
    match offset {
        0 => Width::Sb,
        1 => Width::Ub,
        2 => Width::Sh,
        3 => Width::Uh,
        4 => Width::Sw,
        5 => Width::Uw,
        _ => Width::Full,
    }
}

const fn use_site_blk(site: UseSite) -> BlkId {
    match site {
        UseSite::Phi(bid, _) | UseSite::Ins(bid, _) | UseSite::Jmp(bid) => bid,
    }
}

/// Populates def/use lists, temporary value widths, classes, and phi equivalence classes (`ssa.c:filluse`).
pub fn filluse(fn_: &mut Fn, _cfg: &CfgInfo) -> UseInfo {
    let ntmps = fn_.tmps.len();
    let mut uses = UseInfo::with_len(ntmps);

    fn_.tmps
        .as_mut_slice()
        .iter_mut()
        .skip(TMP0 as usize)
        .for_each(|tmp| {
            tmp.cls = Cls::Kw;
            tmp.phi_cls = TmpId(0);
            tmp.width = Width::Full;
        });

    let rpo_snap = fn_.rpo.clone();
    rpo_snap.into_iter().for_each(|bid| {
        let nphis = fn_.blks[bid].phis.len();
        (0..nphis).for_each(|phi_idx| {
            if fn_.blks[bid].phis[phi_idx].is_dead() {
                return;
            }
            let Some(tp) = fn_.blks[bid].phis[phi_idx].to.as_tmp() else {
                return;
            };
            let phi_cls = fn_.blks[bid].phis[phi_idx].cls;
            let entry = uses.tmps.ensure(tp);
            entry.def_blk = Some(bid);
            entry.ndef += 1;
            if tp.as_u32() >= TMP0 {
                fn_.tmps[tp].cls = phi_cls.as_cls();
            }
            let tp_root = if tp.as_u32() >= TMP0 {
                Some(phicls(tp, &mut fn_.tmps))
            } else {
                None
            };

            let phi_args: Vec<Ref> = fn_.blks[bid].phis[phi_idx]
                .args
                .iter()
                .map(|&(_, arg)| arg)
                .collect();
            phi_args.into_iter().for_each(|arg| {
                if let Some(t) = arg.as_tmp() {
                    uses.add_use(t, UseSite::Phi(bid, PhiIdx::from_index(phi_idx)));
                    if let Some(root) = tp_root
                        && t.as_u32() >= TMP0
                    {
                        let t_root = phicls(t, &mut fn_.tmps);
                        if t_root != root {
                            fn_.tmps[t_root].phi_cls = root;
                        }
                    }
                }
            });
        });

        let nins = fn_.blks[bid].ins.len();
        (0..nins).for_each(|ins_idx| {
            let ins = fn_.blks[bid].ins[ins_idx];
            if let Some(t) = ins.to.as_tmp() {
                let mut w = Width::Full;
                if ins.op.is_par_bh() {
                    w = width_from_offset(((ins.op as u16) - (Op::Parsb as u16)) as u8);
                }
                if ins.op.is_load() && ins.op != Op::Load {
                    w = width_from_offset(((ins.op as u16) - (Op::Loadsb as u16)) as u8);
                }
                if ins.op.is_ext() {
                    w = width_from_offset(((ins.op as u16) - (Op::Extsb as u16)) as u8);
                }
                if ins.op.is_cmp().is_some() {
                    w = Width::Ub;
                }
                if matches!(w, Width::Sw | Width::Uw) && ins.cls == ValCls::Kw {
                    w = Width::Full;
                }
                if t.as_u32() >= TMP0 {
                    fn_.tmps[t].width = w;
                    fn_.tmps[t].cls = ins.cls.as_cls();
                }
                let entry = uses.tmps.ensure(t);
                entry.def = Some((bid, InsIdx::from_index(ins_idx)));
                entry.def_blk = Some(bid);
                entry.ndef += 1;
            }
            ins.arg.into_iter().for_each(|arg| {
                if let Some(t) = arg.as_tmp() {
                    uses.add_use(t, UseSite::Ins(bid, InsIdx::from_index(ins_idx)));
                }
            });
        });

        if let Some(t) = fn_.blks[bid].jmp.arg.as_tmp() {
            uses.add_use(t, UseSite::Jmp(bid));
        }
    });

    uses
}

fn set_mask_bits(bs: &mut BitSet, mask: u64) {
    (0..64usize)
        .filter(|&bit| ((mask >> bit) & 1) != 0)
        .for_each(|bit| bs.set(bit));
}

fn clear_mask_bits(bs: &mut BitSet, mask: u64) {
    (0..64usize)
        .filter(|&bit| ((mask >> bit) & 1) != 0)
        .for_each(|bit| bs.clear(bit));
}

fn live_on_edge(
    dst: &mut BitSet,
    pred: BlkId,
    succ: BlkId,
    fn_: &Fn,
    in_map: &SecondaryMap<BlkId, BitSet>,
    gen_pred: &mut BitSet,
) {
    dst.copy_from(&in_map[succ]);
    fn_.blks[succ].phis.iter().for_each(|phi| {
        if let Some(t) = phi.to.as_tmp() {
            dst.clear(t.index());
        }
    });
    fn_.blks[succ].phis.iter().for_each(|phi| {
        phi.args.iter().for_each(|&(pblk, arg)| {
            if pblk == pred
                && let Some(t) = arg.as_tmp()
            {
                dst.set(t.index());
                gen_pred.set(t.index());
            }
        });
    });
}

/// Internal liveness helper with `DebugFlags::L` suppressed for pruned SSA (`ssa.c:324-347`).
pub(crate) fn compute_live_for_ssa<T: TargetSpec>(
    fn_: &Fn,
    _cfg: &CfgInfo,
    target: &T,
) -> LiveInfo {
    let nblks = fn_.blks.len();
    let ntmps = fn_.tmps.len();
    let reg_info = target.reg_info();

    let mut in_ = SecondaryMap::with_len(nblks, BitSet::new(ntmps));
    let mut out_ = SecondaryMap::with_len(nblks, BitSet::new(ntmps));
    let mut gen_ = SecondaryMap::with_len(nblks, BitSet::new(ntmps));
    let nlive = SecondaryMap::with_len(nblks, [0i32; 2]);

    let mut scratch_u = BitSet::new(ntmps);
    let mut scratch_v = BitSet::new(ntmps);

    let _ = (0usize..).find(|&iter| {
        let mut changed = false;
        fn_.rpo.iter().rev().copied().for_each(|bid| {
            let blk = &fn_.blks[bid];
            scratch_u.copy_from(&out_[bid]);

            if let Some(s1) = blk.s1 {
                live_on_edge(&mut scratch_v, bid, s1, fn_, &in_, &mut gen_[bid]);
                out_[bid].union_with(&scratch_v);
            }
            if let Some(s2) = blk.s2 {
                live_on_edge(&mut scratch_v, bid, s2, fn_, &in_, &mut gen_[bid]);
                out_[bid].union_with(&scratch_v);
            }
            if out_[bid] != scratch_u {
                changed = true;
            }

            set_mask_bits(&mut out_[bid], reg_info.rglob);
            in_[bid].copy_from(&out_[bid]);

            if blk.jmp.arg.as_call().is_some() {
                let (rmask, _) = target.ret_regs(blk.jmp.arg);
                set_mask_bits(&mut in_[bid], rmask);
            } else if let Some(t) = blk.jmp.arg.as_tmp() {
                gen_[bid].set(t.index());
                in_[bid].set(t.index());
            }

            blk.ins.iter().rev().for_each(|ins| {
                if ins.op == Op::Call && ins.arg[1].as_call().is_some() {
                    let (rmask, _) = target.ret_regs(ins.arg[1]);
                    clear_mask_bits(&mut in_[bid], rmask);
                    let (amask, _) = target.arg_regs(ins.arg[1]);
                    set_mask_bits(&mut in_[bid], amask);
                }
                if let Some(t) = ins.to.as_tmp() {
                    gen_[bid].set(t.index());
                    in_[bid].clear(t.index());
                }
                ins.arg.into_iter().for_each(|arg| match arg {
                    Ref::Mem(mid) => {
                        let mem = fn_.mems[mid];
                        if let Some(bt) = mem.base.as_tmp() {
                            gen_[bid].set(bt.index());
                            in_[bid].set(bt.index());
                        }
                        if let Some(it) = mem.index.as_tmp() {
                            gen_[bid].set(it.index());
                            in_[bid].set(it.index());
                        }
                    }
                    Ref::Tmp(t) => {
                        gen_[bid].set(t.index());
                        in_[bid].set(t.index());
                    }
                    _ => {}
                });
            });
        });
        iter > 0 && !changed
    });

    LiveInfo {
        in_,
        out_,
        gen_,
        nlive,
    }
}

fn ref_index(t: TmpId, fn_: &mut Fn) -> TmpId {
    let name = fn_.tmps[t].name.clone();
    let cls = fn_.tmps[t].cls;
    fn_.new_tmp(Some(&name), cls)
}

fn phiins(
    fn_: &mut Fn,
    dom_info: &DomInfo,
    uses: &UseInfo,
    live: &LiveInfo,
) -> Result<SecondaryMap<TmpId, Option<TmpId>>, CompileError> {
    let nt = fn_.tmps.len();
    let nblks = fn_.blks.len();
    let rpo_snap = fn_.rpo.clone();
    let mut ren_origin: SecondaryMap<TmpId, Option<TmpId>> = SecondaryMap::with_len(nt, None);

    ((TMP0 as usize)..nt).try_for_each(|t_idx| -> Result<(), CompileError> {
        let tid = TmpId::from_index(t_idx);
        if fn_.tmps[tid].phi_cls != TmpId(0) {
            return Ok(());
        }
        if let Some(tu) = uses.tmps.get(tid)
            && tu.ndef == 1
        {
            let def_blk = tu.def_blk;
            let all_same_blk = tu
                .uses
                .iter()
                .all(|&site| Some(use_site_blk(site)) == def_blk);
            if all_same_blk || def_blk == Some(fn_.start) {
                return Ok(());
            }
        }

        let mut in_worklist = BitSet::new(nblks);
        let mut merged_cls = Cls::Kx;
        let mut worklist: Vec<BlkId> = Vec::new();
        let mut visited_blk = SecondaryMap::with_len(nblks, false);

        rpo_snap
            .iter()
            .copied()
            .try_for_each(|bid| -> Result<(), CompileError> {
                let mut local_r = Ref::None;
                let nins = fn_.blks[bid].ins.len();
                (0..nins).try_for_each(|ins_idx| -> Result<(), CompileError> {
                    if local_r != Ref::None {
                        if fn_.blks[bid].ins[ins_idx].arg[0] == Ref::Tmp(tid) {
                            fn_.blks[bid].ins[ins_idx].arg[0] = local_r;
                        }
                        if fn_.blks[bid].ins[ins_idx].arg[1] == Ref::Tmp(tid) {
                            fn_.blks[bid].ins[ins_idx].arg[1] = local_r;
                        }
                    }
                    if fn_.blks[bid].ins[ins_idx].to == Ref::Tmp(tid) {
                        if !live.out_[bid].contains(tid.index()) {
                            let fresh = ref_index(tid, fn_);
                            local_r = Ref::Tmp(fresh);
                            fn_.blks[bid].ins[ins_idx].to = local_r;
                        } else {
                            if !in_worklist.contains(bid.index()) {
                                in_worklist.set(bid.index());
                                worklist.push(bid);
                            }
                            let ins_cls = fn_.blks[bid].ins[ins_idx].cls.as_cls();
                            if merged_cls.merge(ins_cls).is_err() {
                                return Err(CompileError::InvalidInput {
                                    context: fn_.name.clone(),
                                    message: format!(
                                        "conflicting classes for temporary %{} during SSA construction",
                                        fn_.tmps[tid].name
                                    ),
                                });
                            }
                        }
                    }
                    Ok(())
                })?;
                if local_r != Ref::None && fn_.blks[bid].jmp.arg == Ref::Tmp(tid) {
                    fn_.blks[bid].jmp.arg = local_r;
                }
                Ok(())
            })?;

        let defs = in_worklist.clone();
        // §6 Loop Justification #4: iterated dominance-frontier worklist for pruned SSA phi insertion.
        while let Some(b) = worklist.pop() {
            ren_origin.set(tid, Some(tid));
            in_worklist.clear(b.index());
            dom_info.fron[b]
                .iter()
                .copied()
                .try_for_each(|a| -> Result<(), CompileError> {
                    if !visited_blk[a] {
                        visited_blk[a] = true;
                        if live.in_[a].contains(tid.index()) {
                            let phi_cls = ValCls::try_from(merged_cls).map_err(|()| {
                                CompileError::InvalidInput {
                                    context: fn_.name.clone(),
                                    message: format!(
                                        "unresolved class for temporary %{} during SSA construction",
                                        fn_.tmps[tid].name
                                    ),
                                }
                            })?;
                            fn_.blks[a].phis.push(Phi {
                                to: Ref::Tmp(tid),
                                cls: phi_cls,
                                args: Vec::new(),
                            });
                            if !defs.contains(a.index()) && !in_worklist.contains(a.index()) {
                                in_worklist.set(a.index());
                                worklist.push(a);
                            }
                        }
                    }
                    Ok(())
                })?;
        }
        Ok(())
    })?;

    Ok(ren_origin)
}

fn ren_def(
    r: &mut Ref,
    b: BlkId,
    stk: &mut SecondaryMap<TmpId, Vec<(BlkId, Ref)>>,
    ren_origin: &mut SecondaryMap<TmpId, Option<TmpId>>,
    fn_: &mut Fn,
) {
    let Some(t) = r.as_tmp() else {
        return;
    };
    let Some(orig) = ren_origin.get(t).copied().flatten() else {
        return;
    };
    let fresh = ref_index(t, fn_);
    // Tag the renamed temporary with `orig` so back-edge phi filling resolves `stk[orig]` (`ssa.c:249`).
    ren_origin.set(fresh, Some(orig));
    stk[orig].push((b, Ref::Tmp(fresh)));
    *r = Ref::Tmp(fresh);
}

fn get_stk(
    t: TmpId,
    b: BlkId,
    stk: &mut SecondaryMap<TmpId, Vec<(BlkId, Ref)>>,
    fn_: &Fn,
    dom_info: &DomInfo,
) -> Ref {
    let stack = &mut stk[t];
    let keep_len = stack
        .iter()
        .rposition(|&(def_b, _)| dom(def_b, b, fn_, dom_info))
        .map_or(0, |pos| pos + 1);
    stack.truncate(keep_len);
    stack.last().map_or(Ref::UNDEF, |&(_, r)| r)
}

fn ren_blk(
    b: BlkId,
    stk: &mut SecondaryMap<TmpId, Vec<(BlkId, Ref)>>,
    ren_origin: &mut SecondaryMap<TmpId, Option<TmpId>>,
    fn_: &mut Fn,
    dom_info: &DomInfo,
) {
    let nphis = fn_.blks[b].phis.len();
    (0..nphis).for_each(|phi_idx| {
        let mut to = fn_.blks[b].phis[phi_idx].to;
        ren_def(&mut to, b, stk, ren_origin, fn_);
        fn_.blks[b].phis[phi_idx].to = to;
    });

    let nins = fn_.blks[b].ins.len();
    (0..nins).for_each(|ins_idx| {
        [0usize, 1usize].into_iter().for_each(|m| {
            if let Some(t) = fn_.blks[b].ins[ins_idx].arg[m].as_tmp()
                && let Some(orig) = ren_origin.get(t).copied().flatten()
            {
                fn_.blks[b].ins[ins_idx].arg[m] = get_stk(orig, b, stk, fn_, dom_info);
            }
        });
        let mut to = fn_.blks[b].ins[ins_idx].to;
        ren_def(&mut to, b, stk, ren_origin, fn_);
        fn_.blks[b].ins[ins_idx].to = to;
    });

    if let Some(t) = fn_.blks[b].jmp.arg.as_tmp()
        && let Some(orig) = ren_origin.get(t).copied().flatten()
    {
        fn_.blks[b].jmp.arg = get_stk(orig, b, stk, fn_, dom_info);
    }

    let succs = [
        fn_.blks[b].s1,
        (fn_.blks[b].s2 != fn_.blks[b].s1)
            .then_some(fn_.blks[b].s2)
            .flatten(),
    ];
    succs.into_iter().flatten().for_each(|s| {
        let snphis = fn_.blks[s].phis.len();
        (0..snphis).for_each(|phi_idx| {
            if let Some(t) = fn_.blks[s].phis[phi_idx].to.as_tmp()
                && let Some(orig) = ren_origin.get(t).copied().flatten()
            {
                let val = get_stk(orig, b, stk, fn_, dom_info);
                fn_.blks[s].phis[phi_idx].args.push((b, val));
            }
        });
    });

    dom_info.dom_children[b]
        .iter()
        .copied()
        .for_each(|child| ren_blk(child, stk, ren_origin, fn_, dom_info));
}

/// Constructs pruned SSA form and returns the computed `DomInfo` (`ssa.c:ssa`).
pub fn ssa<T: TargetSpec>(
    fn_: &mut Fn,
    cfg: &CfgInfo,
    uses: &UseInfo,
    target: &T,
    mut dbg: Option<&mut DebugCtx<'_>>,
) -> Result<DomInfo, CompileError> {
    let mut dom_info = filldom(fn_, cfg);

    if let Some(ctx) = dbg.as_deref_mut()
        && ctx.is_enabled(DebugFlags::N)
    {
        let _ = writeln!(ctx.out, "\n> Dominators:");
        fn_.rpo.iter().copied().for_each(|b1| {
            if !dom_info.dom_children[b1].is_empty() {
                let _ = write!(ctx.out, "{:>10}:", fn_.blks[b1].name);
                dom_info.dom_children[b1].iter().copied().for_each(|child| {
                    let _ = write!(ctx.out, " {}", fn_.blks[child].name);
                });
                let _ = writeln!(ctx.out);
            }
        });
    }

    fillfron(fn_, cfg, &mut dom_info);
    // Internal liveness runs with `DebugFlags::L` masked (`ssa.c:324-325`).
    let live = compute_live_for_ssa(fn_, cfg, target);

    let orig_ntmp = fn_.tmps.len();
    let mut ren_origin = phiins(fn_, &dom_info, uses, &live)?;
    let mut stk: SecondaryMap<TmpId, Vec<(BlkId, Ref)>> = SecondaryMap::with_len_default(orig_ntmp);
    if !fn_.rpo.is_empty() {
        ren_blk(fn_.start, &mut stk, &mut ren_origin, fn_, &dom_info);
    }

    if let Some(ctx) = dbg
        && ctx.is_enabled(DebugFlags::N)
    {
        let _ = writeln!(ctx.out, "\n> After SSA construction:");
        let _ = print_fn(fn_, ctx.interner, ctx.out);
    }

    Ok(dom_info)
}

fn phi_check_violates(phi: &Phi, def_blk: BlkId, r: Ref, fn_: &Fn, dom_info: &DomInfo) -> bool {
    phi.args.iter().any(|&(pred_blk, arg)| {
        arg == r && pred_blk != def_blk && !sdom(def_blk, pred_blk, fn_, dom_info)
    })
}

/// Verifies strict SSA invariants: single definition, defined-before-use, and dominance (`ssa.c:ssacheck`).
pub fn ssacheck(
    fn_: &Fn,
    _cfg: &CfgInfo,
    dom_info: &DomInfo,
    uses: &UseInfo,
) -> Result<(), CompileError> {
    let ntmps = fn_.tmps.len();
    ((TMP0 as usize)..ntmps).try_for_each(|t_idx| -> Result<(), CompileError> {
        let tid = TmpId::from_index(t_idx);
        let Some(tu) = uses.tmps.get(tid) else {
            return Ok(());
        };
        if tu.ndef > 1 {
            return Err(CompileError::InvalidInput {
                context: fn_.name.clone(),
                message: format!(
                    "ssa temporary %{} defined more than once",
                    fn_.tmps[tid].name
                ),
            });
        }
        if tu.nuse > 0 && tu.ndef == 0 {
            let blk_name = tu
                .uses
                .first()
                .map(|&site| fn_.blks[use_site_blk(site)].name.as_str())
                .unwrap_or("<unknown>");
            return Err(CompileError::InvalidInput {
                context: fn_.name.clone(),
                message: format!(
                    "ssa temporary %{} is used undefined in @{blk_name}",
                    fn_.tmps[tid].name
                ),
            });
        }
        Ok(())
    })?;

    fn_.rpo
        .iter()
        .copied()
        .try_for_each(|b| -> Result<(), CompileError> {
            fn_.blks[b]
                .phis
                .iter()
                .filter(|phi| !phi.is_dead())
                .try_for_each(|phi| -> Result<(), CompileError> {
                    let Some(tid) = phi.to.as_tmp() else {
                        return Ok(());
                    };
                    if tid.as_u32() < TMP0 {
                        return Ok(());
                    }
                    let Some(tu) = uses.tmps.get(tid) else {
                        return Ok(());
                    };
                    tu.uses
                        .iter()
                        .copied()
                        .try_for_each(|site| -> Result<(), CompileError> {
                            let bad = match site {
                                UseSite::Phi(ub, pidx) => phi_check_violates(
                                    &fn_.blks[ub].phis[pidx.as_usize()],
                                    b,
                                    phi.to,
                                    fn_,
                                    dom_info,
                                ),
                                UseSite::Ins(ub, _) | UseSite::Jmp(ub) => {
                                    ub != b && !sdom(b, ub, fn_, dom_info)
                                }
                            };
                            if bad {
                                let ub = use_site_blk(site);
                                return Err(CompileError::InvalidInput {
                                    context: fn_.name.clone(),
                                    message: format!(
                                        "ssa temporary %{} is used undefined in @{}",
                                        fn_.tmps[tid].name, fn_.blks[ub].name
                                    ),
                                });
                            }
                            Ok(())
                        })
                })?;

            fn_.blks[b].ins.iter().enumerate().try_for_each(
                |(ins_idx, ins)| -> Result<(), CompileError> {
                    let Some(tid) = ins.to.as_tmp() else {
                        return Ok(());
                    };
                    if tid.as_u32() < TMP0 {
                        return Ok(());
                    }
                    let Some(tu) = uses.tmps.get(tid) else {
                        return Ok(());
                    };
                    tu.uses
                        .iter()
                        .copied()
                        .try_for_each(|site| -> Result<(), CompileError> {
                            let bad = match site {
                                UseSite::Phi(ub, pidx) => phi_check_violates(
                                    &fn_.blks[ub].phis[pidx.as_usize()],
                                    b,
                                    ins.to,
                                    fn_,
                                    dom_info,
                                ),
                                UseSite::Ins(ub, uidx) => {
                                    if ub == b {
                                        uidx.as_usize() <= ins_idx
                                    } else {
                                        !sdom(b, ub, fn_, dom_info)
                                    }
                                }
                                UseSite::Jmp(ub) => ub != b && !sdom(b, ub, fn_, dom_info),
                            };
                            if bad {
                                let ub = use_site_blk(site);
                                return Err(CompileError::InvalidInput {
                                    context: fn_.name.clone(),
                                    message: format!(
                                        "ssa temporary %{} is used undefined in @{}",
                                        fn_.tmps[tid].name, fn_.blks[ub].name
                                    ),
                                });
                            }
                            Ok(())
                        })
                },
            )
        })
}
