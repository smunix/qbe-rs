//! Control-flow graph construction, dominators, dominance frontiers, loop weighting, and CFG simplification.

use itertools::Itertools;
use qbe_ir::{
    Blk, BlkId, CfgInfo, DebugCtx, DebugFlags, DomInfo, Fn, Ins, Jmp, JmpKind, LoopInfo, Op, Ref,
    SecondaryMap, print_fn,
};

fn porec(
    bid: BlkId,
    fn_: &Fn,
    loop_info: Option<&LoopInfo>,
    visited: &mut SecondaryMap<BlkId, bool>,
    postorder: &mut Vec<BlkId>,
) {
    if visited[bid] {
        return;
    }
    visited[bid] = true;

    let blk = &fn_.blks[bid];
    let (first, second) = match (blk.s1, blk.s2) {
        (Some(s1), Some(s2)) => {
            let w1 = loop_info
                .and_then(|l| l.weight.get(s1).copied())
                .unwrap_or(0);
            let w2 = loop_info
                .and_then(|l| l.weight.get(s2).copied())
                .unwrap_or(0);
            // Visit the colder successor first so the hotter successor finishes later in postorder
            // and therefore lands immediately after `bid` in RPO fallthrough order (`cfg.c:73`).
            if w1 > w2 {
                (Some(s2), Some(s1))
            } else {
                (Some(s1), Some(s2))
            }
        }
        pair => pair,
    };

    if let Some(s) = first {
        porec(s, fn_, loop_info, visited, postorder);
    }
    if let Some(s) = second {
        porec(s, fn_, loop_info, visited, postorder);
    }
    postorder.push(bid);
}

/// Computes `Fn.rpo`, `Blk.rpo_id`, predecessor lists, and prunes dead `Phi` edges (`cfg.c:fillcfg`).
pub fn fillcfg(fn_: &mut Fn, loop_info: Option<&LoopInfo>) -> CfgInfo {
    let nblks = fn_.blks.len();
    fn_.blks.iter_mut().for_each(|blk| blk.rpo_id = None);
    fn_.rpo.clear();

    if nblks == 0 {
        return CfgInfo::default();
    }

    let mut visited = SecondaryMap::with_len(nblks, false);
    let mut postorder = Vec::with_capacity(nblks);
    porec(fn_.start, fn_, loop_info, &mut visited, &mut postorder);
    postorder.reverse();

    postorder.iter().enumerate().for_each(|(idx, &bid)| {
        fn_.blks[bid].rpo_id = Some(idx as u32);
    });
    fn_.rpo = postorder;

    let mut preds: SecondaryMap<BlkId, Vec<BlkId>> = SecondaryMap::with_len_default(nblks);
    fn_.rpo.iter().copied().for_each(|bid| {
        let blk = &fn_.blks[bid];
        if let Some(s1) = blk.s1 {
            preds[s1].push(bid);
        }
        if let Some(s2) = blk.s2
            && blk.s2 != blk.s1
        {
            preds[s2].push(bid);
        }
    });

    let rpo_snap = fn_.rpo.clone();
    rpo_snap.into_iter().for_each(|bid| {
        let mut phis = std::mem::take(&mut fn_.blks[bid].phis);
        phis.iter_mut().for_each(|phi| {
            phi.args.retain(|&(bp, _)| {
                let pred = &fn_.blks[bp];
                pred.rpo_id.is_some() && (pred.s1 == Some(bid) || pred.s2 == Some(bid))
            });
        });
        fn_.blks[bid].phis = phis;
    });

    CfgInfo { preds }
}

fn intersect(
    b1: Option<BlkId>,
    mut b2: BlkId,
    fn_: &Fn,
    idom: &SecondaryMap<BlkId, Option<BlkId>>,
) -> BlkId {
    let Some(mut b1) = b1 else {
        return b2;
    };
    // §6 Loop Justification #1: Cooper-Harvey-Kennedy dual-finger dominator intersection.
    while b1 != b2 {
        if fn_.blks[b1].rpo_id < fn_.blks[b2].rpo_id {
            std::mem::swap(&mut b1, &mut b2);
        }
        // §6 Loop Justification #1: ascend idom chain until rpo_id(b1) <= rpo_id(b2).
        while fn_.blks[b1].rpo_id > fn_.blks[b2].rpo_id {
            b1 = idom[b1].expect("reachable block must have an immediate dominator");
        }
    }
    b1
}

/// Computes dominator tree (`idom`, `dom_children`) and eagerly populates `depth` (`cfg.c:filldom`/`filldepth`).
pub fn filldom(fn_: &Fn, cfg: &CfgInfo) -> DomInfo {
    let nblks = fn_.blks.len();
    let mut idom: SecondaryMap<BlkId, Option<BlkId>> = SecondaryMap::with_len(nblks, None);
    let mut dom_children: SecondaryMap<BlkId, Vec<BlkId>> = SecondaryMap::with_len_default(nblks);
    let fron: SecondaryMap<BlkId, Vec<BlkId>> = SecondaryMap::with_len_default(nblks);
    let mut depth: SecondaryMap<BlkId, u32> = SecondaryMap::with_len(nblks, 0);

    if fn_.rpo.is_empty() {
        return DomInfo {
            idom,
            dom_children,
            fron,
            depth,
        };
    }

    let mut changed = true;
    // §6 Loop Justification #1: Cooper-Harvey-Kennedy iterative dominator fixed-point.
    while changed {
        changed = false;
        fn_.rpo.iter().skip(1).copied().for_each(|b| {
            let d = cfg.preds[b]
                .iter()
                .copied()
                .filter(|&p| idom[p].is_some() || p == fn_.start)
                .fold(None, |acc, p| Some(intersect(acc, p, fn_, &idom)));
            if d != idom[b] {
                idom[b] = d;
                changed = true;
            }
        });
    }

    depth[fn_.start] = 0;
    fn_.rpo.iter().skip(1).copied().for_each(|b| {
        if let Some(d) = idom[b] {
            debug_assert_ne!(d, b);
            dom_children[d].push(b);
            depth[b] = depth[d] + 1;
        }
    });

    DomInfo {
        idom,
        dom_children,
        fron,
        depth,
    }
}

fn sdom_with_idom(
    b1: BlkId,
    b2: BlkId,
    fn_: &Fn,
    idom: &SecondaryMap<BlkId, Option<BlkId>>,
) -> bool {
    if b1 == b2 {
        return false;
    }
    let Some(target_rpo) = fn_.blks[b1].rpo_id else {
        return false;
    };
    let reached = std::iter::successors(Some(b2), |&cur| {
        let cur_rpo = fn_.blks[cur].rpo_id?;
        (cur_rpo > target_rpo).then(|| idom[cur]).flatten()
    })
    .last();
    reached == Some(b1)
}

/// Returns `true` iff `b1` strictly dominates `b2` (`cfg.c:sdom`).
pub fn sdom(b1: BlkId, b2: BlkId, fn_: &Fn, dom: &DomInfo) -> bool {
    sdom_with_idom(b1, b2, fn_, &dom.idom)
}

/// Returns `true` iff `b1` dominates `b2` (`cfg.c:dom`).
#[inline]
pub fn dom(b1: BlkId, b2: BlkId, fn_: &Fn, dom_info: &DomInfo) -> bool {
    b1 == b2 || sdom(b1, b2, fn_, dom_info)
}

/// Computes dominance frontiers for every reachable block (`cfg.c:fillfron`).
pub fn fillfron(fn_: &Fn, _cfg: &CfgInfo, dom_info: &mut DomInfo) {
    let DomInfo { idom, fron, .. } = dom_info;
    fron.ensure_len(fn_.blks.len());
    fn_.rpo.iter().copied().for_each(|b| fron[b].clear());

    fn_.rpo.iter().copied().for_each(|b| {
        let blk = &fn_.blks[b];
        [blk.s1, blk.s2].into_iter().flatten().for_each(|succ| {
            std::iter::successors(Some(b), |&a| idom[a])
                .take_while(|&a| !sdom_with_idom(a, succ, fn_, idom))
                .for_each(|a| {
                    if !fron[a].contains(&succ) {
                        fron[a].push(succ);
                    }
                });
        });
    });
}

/// Returns the least common ancestor of `b1` and `b2` in the dominator tree (`cfg.c:lca`).
pub fn lca(b1: Option<BlkId>, b2: Option<BlkId>, dom_info: &DomInfo) -> Option<BlkId> {
    let (mut a, mut b) = match (b1, b2) {
        (None, x) | (x, None) => return x,
        (Some(a), Some(b)) => (a, b),
    };
    if dom_info.depth[a] > dom_info.depth[b] {
        let diff = dom_info.depth[a] - dom_info.depth[b];
        a = (0..diff).try_fold(a, |cur, _| dom_info.idom[cur])?;
    } else if dom_info.depth[b] > dom_info.depth[a] {
        let diff = dom_info.depth[b] - dom_info.depth[a];
        b = (0..diff).try_fold(b, |cur, _| dom_info.idom[cur])?;
    }
    let (x, y) = std::iter::successors(Some((a, b)), |&(x, y)| {
        if x == y {
            None
        } else {
            Some((dom_info.idom[x]?, dom_info.idom[y]?))
        }
    })
    .last()?;
    (x == y).then_some(x)
}

fn loopmark<F>(
    hd: BlkId,
    hd_rpo: u32,
    b: BlkId,
    fn_: &Fn,
    cfg: &CfgInfo,
    visit: &mut SecondaryMap<BlkId, Option<u32>>,
    f: &mut F,
) where
    F: FnMut(BlkId, BlkId),
{
    let Some(b_rpo) = fn_.blks[b].rpo_id else {
        return;
    };
    if b_rpo < hd_rpo || visit[b] == Some(hd_rpo) {
        return;
    }
    visit[b] = Some(hd_rpo);
    f(hd, b);
    cfg.preds[b]
        .iter()
        .copied()
        .for_each(|p| loopmark(hd, hd_rpo, p, fn_, cfg, visit, f));
}

/// Visits every `(loop_header, block)` pair across all natural loops (`cfg.c:loopiter`).
pub fn loopiter<F>(fn_: &Fn, cfg: &CfgInfo, mut f: F)
where
    F: FnMut(BlkId, BlkId),
{
    let mut visit: SecondaryMap<BlkId, Option<u32>> = SecondaryMap::with_len(fn_.blks.len(), None);
    fn_.rpo.iter().copied().enumerate().for_each(|(n, b)| {
        let n_u32 = n as u32;
        cfg.preds[b]
            .iter()
            .copied()
            .filter(|&p| fn_.blks[p].rpo_id.is_some_and(|pid| pid >= n_u32))
            .for_each(|p| loopmark(b, n_u32, p, fn_, cfg, &mut visit, &mut f));
    });
}

/// Assigns `10^depth` loop nesting weights (minimum `1` for reachable blocks; `cfg.c:fillloop`).
pub fn fillloop(fn_: &Fn, cfg: &CfgInfo) -> LoopInfo {
    let mut weight = SecondaryMap::with_len(fn_.blks.len(), 0i32);
    fn_.rpo.iter().copied().for_each(|b| weight[b] = 1);
    loopiter(fn_, cfg, |_hd, b| {
        weight[b] = weight[b].saturating_mul(10);
    });
    LoopInfo { weight }
}

fn uf_find(b: BlkId, uf: &mut SecondaryMap<BlkId, Option<BlkId>>) -> BlkId {
    if let Some(parent) = uf[b] {
        let root = uf_find(parent, uf);
        uf[b] = Some(root);
        root
    } else {
        b
    }
}

/// Creates a shared `Ret0` block and folds empty jump trampolines (`cfg.c:simpljmp`).
pub fn simpljmp(fn_: &mut Fn, _cfg: &CfgInfo, loop_info: &mut LoopInfo) {
    let mut ret_blk = Blk::new("");
    ret_blk.jmp = Jmp::new(JmpKind::Ret0, Ref::None);
    let ret_id = fn_.blks.push(ret_blk);
    loop_info.weight.set(ret_id, 0);

    let mut uf: SecondaryMap<BlkId, Option<BlkId>> = SecondaryMap::with_len(fn_.blks.len(), None);
    let rpo_snap = fn_.rpo.clone();

    rpo_snap.iter().copied().for_each(|b| {
        debug_assert!(fn_.blks[b].phis.is_empty());
        if fn_.blks[b].jmp.kind == JmpKind::Ret0 {
            fn_.blks[b].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
            fn_.blks[b].s1 = Some(ret_id);
            fn_.blks[b].s2 = None;
        }
        if fn_.blks[b].ins.is_empty()
            && fn_.blks[b].jmp.kind == JmpKind::Jmp
            && let Some(s1) = fn_.blks[b].s1
        {
            let target = uf_find(s1, &mut uf);
            fn_.blks[b].s1 = Some(target);
            if target != b {
                uf[b] = Some(target);
            }
        }
    });

    rpo_snap.into_iter().for_each(|b| {
        if let Some(s1) = fn_.blks[b].s1 {
            fn_.blks[b].s1 = Some(uf_find(s1, &mut uf));
        }
        if let Some(s2) = fn_.blks[b].s2 {
            fn_.blks[b].s2 = Some(uf_find(s2, &mut uf));
        }
        if fn_.blks[b].s1.is_some() && fn_.blks[b].s1 == fn_.blks[b].s2 {
            fn_.blks[b].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
            fn_.blks[b].s2 = None;
        }
    });
}

fn reach_rec(b: BlkId, to: BlkId, fn_: &Fn, visited: &mut SecondaryMap<BlkId, bool>) -> bool {
    if b == to {
        return true;
    }
    if visited[b] {
        return false;
    }
    visited[b] = true;
    let blk = &fn_.blks[b];
    blk.s1.is_some_and(|s| reach_rec(s, to, fn_, visited))
        || blk.s2.is_some_and(|s| reach_rec(s, to, fn_, visited))
}

/// Returns `true` iff `to` is reachable from `from` (`cfg.c:reaches`).
pub fn reaches(fn_: &Fn, from: BlkId, to: BlkId) -> bool {
    let mut visited = SecondaryMap::with_len(fn_.blks.len(), false);
    reach_rec(from, to, fn_, &mut visited)
}

/// Returns `true` iff `to` is reachable from `from` without passing through `excl` (`cfg.c:reachesnotvia`).
pub fn reaches_not_via(fn_: &Fn, from: BlkId, to: BlkId, excl: BlkId) -> bool {
    let mut visited = SecondaryMap::with_len(fn_.blks.len(), false);
    visited[excl] = true;
    reach_rec(from, to, fn_, &mut visited)
}

/// Recognizes an if-then/if-then-else diamond rooted at `ifb`, returning `(thenb, elseb, joinb)` (`cfg.c:ifgraph`).
pub fn ifgraph(ifb: BlkId, fn_: &Fn, cfg: &CfgInfo) -> Option<(BlkId, BlkId, BlkId)> {
    let blk = &fn_.blks[ifb];
    if blk.jmp.kind != JmpKind::Jnz {
        return None;
    }
    let (raw_s1, raw_s2) = (blk.s1?, blk.s2?);
    let swapped = fn_.blks[raw_s1].rpo_id > fn_.blks[raw_s2].rpo_id;
    let (s1, s2) = if swapped {
        (raw_s2, raw_s1)
    } else {
        (raw_s1, raw_s2)
    };
    if s1 == s2 {
        return None;
    }
    if fn_.blks[s1].jmp.kind != JmpKind::Jmp || cfg.preds[s1].len() != 1 {
        return None;
    }
    if fn_.blks[s1].s1 == Some(s2) {
        if cfg.preds[s2].len() != 2 {
            return None;
        }
        return Some(if swapped {
            (ifb, s1, s2)
        } else {
            (s1, ifb, s2)
        });
    }
    if fn_.blks[s2].jmp.kind != JmpKind::Jmp || cfg.preds[s2].len() != 1 {
        return None;
    }
    let join = fn_.blks[s1].s1?;
    if fn_.blks[s2].s1 != Some(join) || cfg.preds[join].len() != 2 {
        return None;
    }
    debug_assert_ne!(join, ifb);
    Some(if swapped {
        (s2, s1, join)
    } else {
        (s1, s2, join)
    })
}

#[derive(Copy, Clone, Eq, PartialEq, Debug, Default)]
struct CfgJmp {
    kind: JmpKind,
    arg: Ref,
    s1: Option<BlkId>,
    s2: Option<BlkId>,
}

/// Eliminates single-predecessor phis, merges linear blocks, and collapses empty `jnz` diamonds (`cfg.c:simplcfg`).
pub fn simplcfg(fn_: &mut Fn, cfg: &mut CfgInfo, mut dbg: Option<&mut DebugCtx<'_>>) {
    if let Some(ctx) = dbg.as_deref_mut()
        && ctx.is_enabled(DebugFlags::C)
    {
        let _ = writeln!(ctx.out, "\n> Before CFG simplification:");
        let _ = print_fn(fn_, ctx.interner, ctx.out);
    }

    let rpo_snap = fn_.rpo.clone();
    rpo_snap.iter().copied().for_each(|b| {
        if cfg.preds[b].len() == 1 {
            let bb = cfg.preds[b][0];
            let phis = std::mem::take(&mut fn_.blks[b].phis);
            phis.into_iter().filter(|p| !p.is_dead()).for_each(|p| {
                let arg0 = p
                    .arg_for(bb)
                    .expect("single-predecessor phi must contain predecessor edge");
                fn_.blks[bb]
                    .ins
                    .push(Ins::new(Op::Copy, p.cls, p.to, arg0, Ref::None));
            });
        }
    });

    let nblks = fn_.blks.len();
    let mut jmp = SecondaryMap::with_len(nblks, CfgJmp::default());
    let mut empty = SecondaryMap::with_len(nblks, false);
    let mut dead = SecondaryMap::with_len(nblks, false);

    rpo_snap.iter().copied().for_each(|b| {
        let blk = &fn_.blks[b];
        jmp[b] = CfgJmp {
            kind: blk.jmp.kind,
            arg: blk.jmp.arg,
            s1: blk.s1,
            s2: blk.s2,
        };
        empty[b] = blk.phis.is_empty()
            && blk
                .ins
                .iter()
                .all(|ins| matches!(ins.op, Op::Nop | Op::Dbgloc));
    });

    let mut done = false;
    // §6 Loop Justification #3: convergent CFG block-merging & empty jnz diamond collapse.
    while !done {
        done = true;
        rpo_snap.iter().copied().for_each(|b| {
            if dead[b] {
                return;
            }
            let j = jmp[b];
            if j.kind == JmpKind::Jmp
                && let Some(s1) = j.s1
                && s1 != b
                && !dead[s1]
                && cfg.preds[s1].len() == 1
            {
                debug_assert!(fn_.blks[s1].phis.is_empty());
                let s1_ins = std::mem::take(&mut fn_.blks[s1].ins);
                fn_.blks[b]
                    .ins
                    .extend(s1_ins.into_iter().filter(|ins| ins.op != Op::Nop));
                empty[b] &= empty[s1];
                let jj = jmp[s1];
                [jj.s1, jj.s2]
                    .into_iter()
                    .flatten()
                    .unique()
                    .for_each(|bb| {
                        fn_.blks[bb].phis.iter_mut().for_each(|phi| {
                            phi.args.iter_mut().for_each(|(pred, _)| {
                                if *pred == s1 {
                                    *pred = b;
                                }
                            });
                        });
                    });
                dead[s1] = true;
                jmp[b] = jj;
                done = false;
            } else if j.kind == JmpKind::Jnz
                && let (Some(s1), Some(s2)) = (j.s1, j.s2)
            {
                if s1 == s2 {
                    jmp[b] = CfgJmp {
                        kind: JmpKind::Jmp,
                        arg: Ref::None,
                        s1: Some(s1),
                        s2: None,
                    };
                    done = false;
                } else if !dead[s1] && !dead[s2] && empty[s1] && empty[s2] && jmp[s1] == jmp[s2] {
                    let target_jmp = jmp[s1];
                    let target_no_phi = [target_jmp.s1, target_jmp.s2]
                        .into_iter()
                        .flatten()
                        .all(|t| fn_.blks[t].phis.is_empty());
                    if target_no_phi {
                        jmp[b] = target_jmp;
                        done = false;
                    }
                }
            }
        });
    }

    rpo_snap.into_iter().for_each(|b| {
        if !dead[b] {
            let j = jmp[b];
            fn_.blks[b].jmp = Jmp::new(j.kind, j.arg);
            fn_.blks[b].s1 = j.s1;
            fn_.blks[b].s2 = j.s2;
            debug_assert!(j.s1.is_none_or(|s| !dead[s]));
            debug_assert!(j.s2.is_none_or(|s| !dead[s]));
        }
    });

    *cfg = fillcfg(fn_, None);

    if let Some(ctx) = dbg
        && ctx.is_enabled(DebugFlags::C)
    {
        let _ = writeln!(ctx.out, "\n> After CFG simplification:");
        let _ = print_fn(fn_, ctx.interner, ctx.out);
    }
}
