//! Click's global code motion, loop-invariant hoisting, cheap op sinking, and block scheduling (`gcm.c`).

use qbe_ir::{
    BlkId, CfgInfo, DebugCtx, DebugFlags, DomInfo, Fn, Idx, Ins, InsIdx, LoopInfo, Op, PhiIdx, Ref,
    SecondaryMap, TmpId, UseInfo, UseSite, igroup, print_fn,
};

use crate::cfg::{dom, fillloop, lca};
use crate::ssa::filluse;

#[inline]
const fn is_div_wl(ins: &Ins) -> bool {
    matches!(ins.op, Op::Div | Op::Rem | Op::Udiv | Op::Urem) && ins.cls.kbase() == 0
}

/// Returns `true` if `ins` cannot float across basic blocks (`gcm.c:pinned`).
#[inline]
pub fn pinned(ins: &Ins) -> bool {
    ins.op.flags().pinned() || is_div_wl(ins)
}

#[inline]
const fn can_elim(ins: &Ins) -> bool {
    ins.op.is_load() || ins.op.is_alloc() || is_div_wl(ins)
}

fn schedearly(
    fn_: &Fn,
    r: Ref,
    dom_info: &DomInfo,
    uses: &UseInfo,
    gcmbid: &mut SecondaryMap<TmpId, Option<BlkId>>,
) -> BlkId {
    let Some(tid) = r.as_tmp() else {
        return fn_.start;
    };
    if let Some(bid) = gcmbid[tid] {
        return bid;
    }
    let Some(tu) = uses.tmps.get(tid) else {
        return fn_.start;
    };
    let Some((db, di)) = tu.def else {
        let def_blk = tu.def_blk.unwrap_or(fn_.start);
        gcmbid[tid] = Some(def_blk);
        return def_blk;
    };

    // Mark as visiting with `start` to break cyclic self-references cleanly.
    gcmbid[tid] = Some(fn_.start);
    let early = earlyins(fn_, db, di, dom_info, uses, gcmbid);
    gcmbid[tid] = Some(early);
    early
}

fn earlyins(
    fn_: &Fn,
    bid: BlkId,
    iidx: InsIdx,
    dom_info: &DomInfo,
    uses: &UseInfo,
    gcmbid: &mut SecondaryMap<TmpId, Option<BlkId>>,
) -> BlkId {
    let ins = fn_.blks[bid].ins[iidx.as_usize()];
    let mut b0 = schedearly(fn_, ins.arg[0], dom_info, uses, gcmbid);
    let b1 = schedearly(fn_, ins.arg[1], dom_info, uses, gcmbid);
    if dom_info.depth[b0] < dom_info.depth[b1] {
        debug_assert!(dom(b0, b1, fn_, dom_info));
        b0 = b1;
    }
    if pinned(&ins) { bid } else { b0 }
}

fn earlyblk(
    fn_: &Fn,
    bid: BlkId,
    dom_info: &DomInfo,
    uses: &UseInfo,
    gcmbid: &mut SecondaryMap<TmpId, Option<BlkId>>,
) {
    let blk = &fn_.blks[bid];
    blk.phis.iter().filter(|p| !p.is_dead()).for_each(|p| {
        p.args.iter().for_each(|&(_, arg)| {
            let _ = schedearly(fn_, arg, dom_info, uses, gcmbid);
        });
    });
    blk.ins.iter().filter(|ins| pinned(ins)).for_each(|ins| {
        let _ = schedearly(fn_, ins.arg[0], dom_info, uses, gcmbid);
        let _ = schedearly(fn_, ins.arg[1], dom_info, uses, gcmbid);
    });
    let _ = schedearly(fn_, blk.jmp.arg, dom_info, uses, gcmbid);
}

fn bestbid(
    earlyb: BlkId,
    lateb: Option<BlkId>,
    fn_: &Fn,
    dom_info: &DomInfo,
    loops: &LoopInfo,
) -> Option<BlkId> {
    let lateb = lateb?;
    debug_assert!(dom(earlyb, lateb, fn_, dom_info));
    let best = std::iter::successors(Some(lateb), |&cur| {
        (cur != earlyb).then(|| dom_info.idom[cur]).flatten()
    })
    .fold(lateb, |best, cur| {
        if loops.weight[cur] < loops.weight[best] {
            cur
        } else {
            best
        }
    });
    Some(best)
}

#[allow(clippy::too_many_arguments)]
fn schedlate(
    fn_: &Fn,
    r: Ref,
    dom_info: &DomInfo,
    uses: &UseInfo,
    loops: &LoopInfo,
    visited: &mut SecondaryMap<TmpId, bool>,
    gcmbid: &mut SecondaryMap<TmpId, Option<BlkId>>,
) -> Option<BlkId> {
    let tid = r.as_tmp()?;
    if visited[tid] {
        return gcmbid[tid];
    }
    visited[tid] = true;

    let earlyb = gcmbid[tid]?;
    let tu = uses.tmps.get(tid)?;
    let def_blk = tu.def_blk.unwrap_or(fn_.start);
    gcmbid[tid] = Some(def_blk);

    let lateb = tu.uses.iter().copied().fold(None, |acc, site| {
        let uselate = match site {
            UseSite::Phi(ub, up) => latephi(fn_, ub, up, r, dom_info),
            UseSite::Ins(ub, ui) => lateins(fn_, ub, ui, r, dom_info, uses, loops, visited, gcmbid),
            UseSite::Jmp(ub) => latejmp(fn_, ub, r),
        };
        lca(acc, uselate, dom_info)
    });

    if let Some((db, di)) = tu.def
        && !pinned(&fn_.blks[db].ins[di.as_usize()])
    {
        gcmbid[tid] = bestbid(earlyb, lateb, fn_, dom_info, loops);
    }

    gcmbid[tid]
}

#[allow(clippy::too_many_arguments)]
fn lateins(
    fn_: &Fn,
    bid: BlkId,
    iidx: InsIdx,
    r: Ref,
    dom_info: &DomInfo,
    uses: &UseInfo,
    loops: &LoopInfo,
    visited: &mut SecondaryMap<TmpId, bool>,
    gcmbid: &mut SecondaryMap<TmpId, Option<BlkId>>,
) -> Option<BlkId> {
    let ins = fn_.blks[bid].ins[iidx.as_usize()];
    debug_assert!(ins.arg[0] == r || ins.arg[1] == r);

    let lateb = schedlate(fn_, ins.to, dom_info, uses, loops, visited, gcmbid);
    if pinned(&ins) {
        if lateb.is_none() && can_elim(&ins) {
            return None;
        }
        return Some(bid);
    }
    lateb
}

fn latephi(fn_: &Fn, bid: BlkId, pidx: PhiIdx, r: Ref, dom_info: &DomInfo) -> Option<BlkId> {
    let p = &fn_.blks[bid].phis[pidx.as_usize()];
    if p.is_dead() {
        return None;
    }
    p.args
        .iter()
        .filter(|&&(_, arg)| arg == r)
        .fold(None, |acc, &(pred, _)| lca(acc, Some(pred), dom_info))
}

fn latejmp(fn_: &Fn, bid: BlkId, r: Ref) -> Option<BlkId> {
    if fn_.blks[bid].jmp.arg == Ref::None {
        None
    } else {
        debug_assert_eq!(fn_.blks[bid].jmp.arg, r);
        Some(bid)
    }
}

fn lateblk(
    fn_: &mut Fn,
    bid: BlkId,
    dom_info: &DomInfo,
    uses: &UseInfo,
    loops: &LoopInfo,
    visited: &mut SecondaryMap<TmpId, bool>,
    gcmbid: &mut SecondaryMap<TmpId, Option<BlkId>>,
) {
    let nphis = fn_.blks[bid].phis.len();
    (0..nphis).for_each(|phi_idx| {
        if fn_.blks[bid].phis[phi_idx].is_dead() {
            return;
        }
        let pto = fn_.blks[bid].phis[phi_idx].to;
        if schedlate(fn_, pto, dom_info, uses, loops, visited, gcmbid).is_none() {
            // Tombstone in place so `UseSite::Phi(_, PhiIdx)` handles stay valid during the epoch.
            fn_.blks[bid].phis[phi_idx].args.clear();
        }
    });

    let nins = fn_.blks[bid].ins.len();
    (0..nins).for_each(|ins_idx| {
        let ins = fn_.blks[bid].ins[ins_idx];
        if pinned(&ins) {
            let _ = schedlate(fn_, ins.to, dom_info, uses, loops, visited, gcmbid);
        }
    });
}

fn gcmmove(fn_: &mut Fn, uses: &UseInfo, gcmbid: &SecondaryMap<TmpId, Option<BlkId>>) {
    let ntmps = fn_.tmps.len();
    let moved: Vec<(BlkId, Ins)> = (0..ntmps)
        .filter_map(|t_idx| {
            let tid = TmpId::from_index(t_idx);
            let tu = uses.tmps.get(tid)?;
            let (db, di) = tu.def?;
            let def_blk = tu.def_blk?;
            let target_blk = gcmbid[tid];
            if Some(def_blk) == target_blk {
                return None;
            }
            let ins = fn_.blks[db].ins[di.as_usize()];
            if pinned(&ins) && !can_elim(&ins) {
                return None;
            }
            debug_assert_eq!(ins.to, Ref::Tmp(tid));
            fn_.blks[db].ins[di.as_usize()] = Ins::nop();
            target_blk.and_then(|tb| (ins.op != Op::Nop).then_some((tb, ins)))
        })
        .collect();

    moved.into_iter().for_each(|(tb, ins)| {
        fn_.blks[tb].ins.push(ins);
    });
}

fn schedins(fn_: &mut Fn, bid: BlkId, idx: usize, uses: &UseInfo, vins: &mut Vec<Ins>) -> usize {
    if fn_.blks[bid].ins[idx].op == Op::Nop {
        return idx + 1;
    }
    let range = igroup(&fn_.blks[bid].ins, idx);
    range.clone().for_each(|k| {
        let args = fn_.blks[bid].ins[k].arg;
        args.into_iter().for_each(|arg| {
            if let Some(tid) = arg.as_tmp()
                && let Some((db, di)) = uses.tmps.get(tid).and_then(|u| u.def)
                && db == bid
            {
                let di_usize = di.as_usize();
                if !range.contains(&di_usize) && fn_.blks[bid].ins[di_usize].op != Op::Nop {
                    let _ = schedins(fn_, bid, di_usize, uses, vins);
                }
            }
        });
    });

    range.clone().for_each(|k| {
        let ins = fn_.blks[bid].ins[k];
        if ins.op != Op::Nop {
            vins.push(ins);
        }
        fn_.blks[bid].ins[k] = Ins::nop();
    });
    range.end
}

fn schedblk(fn_: &mut Fn, uses: &UseInfo) {
    let rpo_snap = fn_.rpo.clone();
    rpo_snap.into_iter().for_each(|bid| {
        let nins = fn_.blks[bid].ins.len();
        let mut vins = Vec::with_capacity(nins);
        let _ = std::iter::successors(Some(0usize), |&idx| {
            (idx < nins).then(|| schedins(fn_, bid, idx, uses, &mut vins))
        })
        .last();
        fn_.blks[bid].ins = vins;
    });
}

#[inline]
const fn cheap(ins: &Ins) -> bool {
    if ins.cls.kbase() != 0 {
        return false;
    }
    matches!(
        ins.op,
        Op::Neg
            | Op::Add
            | Op::Sub
            | Op::Mul
            | Op::And
            | Op::Or
            | Op::Xor
            | Op::Sar
            | Op::Shr
            | Op::Shl
    ) || ins.op.is_cmp().is_some()
}

fn sinkref(fn_: &mut Fn, bid: BlkId, r: &mut Ref, uses: &UseInfo, emitted: &mut Vec<(BlkId, Ins)>) {
    let Some(tid) = r.as_tmp() else {
        return;
    };
    let Some(tu) = uses.tmps.get(tid) else {
        return;
    };
    let Some((db, di)) = tu.def else {
        return;
    };
    if tu.def_blk == Some(bid) {
        return;
    }
    let mut ins = fn_.blks[db].ins[di.as_usize()];
    if pinned(&ins) || !cheap(&ins) {
        return;
    }

    let cls = fn_.tmps[tid].cls;
    let fresh = Ref::Tmp(fn_.new_tmp(Some("snk"), cls));
    *r = fresh;
    ins.to = fresh;
    sinkref(fn_, bid, &mut ins.arg[0], uses, emitted);
    sinkref(fn_, bid, &mut ins.arg[1], uses, emitted);
    emitted.push((bid, ins));
}

fn sink(fn_: &mut Fn, uses: &UseInfo) {
    let rpo_snap = fn_.rpo.clone();
    let mut emitted: Vec<(BlkId, Ins)> = Vec::new();
    rpo_snap.into_iter().for_each(|bid| {
        let nins = fn_.blks[bid].ins.len();
        (0..nins).for_each(|idx| {
            let op = fn_.blks[bid].ins[idx].op;
            if op.is_load() {
                let mut a0 = fn_.blks[bid].ins[idx].arg[0];
                sinkref(fn_, bid, &mut a0, uses, &mut emitted);
                fn_.blks[bid].ins[idx].arg[0] = a0;
            } else if op.is_store() {
                let mut a1 = fn_.blks[bid].ins[idx].arg[1];
                sinkref(fn_, bid, &mut a1, uses, &mut emitted);
                fn_.blks[bid].ins[idx].arg[1] = a1;
            }
        });
        let mut jarg = fn_.blks[bid].jmp.arg;
        sinkref(fn_, bid, &mut jarg, uses, &mut emitted);
        fn_.blks[bid].jmp.arg = jarg;
    });

    emitted.into_iter().for_each(|(tb, ins)| {
        fn_.blks[tb].ins.push(ins);
    });
}

/// Runs Click's global code motion, dead-code elimination, sinking, and block scheduling (`gcm.c:gcm`).
pub fn gcm(
    fn_: &mut Fn,
    cfg: &CfgInfo,
    dom: &DomInfo,
    uses: &mut UseInfo,
    dbg: Option<&mut DebugCtx<'_>>,
) {
    if fn_.rpo.is_empty() {
        return;
    }

    let loops = fillloop(fn_, cfg);
    let ntmps = fn_.tmps.len();
    let mut visited = SecondaryMap::with_len(ntmps, false);
    let mut gcmbid: SecondaryMap<TmpId, Option<BlkId>> = SecondaryMap::with_len(ntmps, None);

    let rpo_snap = fn_.rpo.clone();
    rpo_snap
        .iter()
        .copied()
        .for_each(|bid| earlyblk(fn_, bid, dom, uses, &mut gcmbid));
    rpo_snap
        .iter()
        .copied()
        .for_each(|bid| lateblk(fn_, bid, dom, uses, &loops, &mut visited, &mut gcmbid));

    gcmmove(fn_, uses, &gcmbid);

    // Compact tombstoned phis at `UseInfo` epoch end before internal `filluse`.
    rpo_snap.iter().copied().for_each(|bid| {
        fn_.blks[bid].phis.retain(|p| !p.is_dead());
    });

    *uses = filluse(fn_, cfg);
    sink(fn_, uses);
    *uses = filluse(fn_, cfg);
    schedblk(fn_, uses);

    if let Some(ctx) = dbg
        && ctx.is_enabled(DebugFlags::G)
    {
        let _ = writeln!(ctx.out, "\n> After GCM:");
        let _ = print_fn(fn_, ctx.interner, ctx.out);
    }
}
