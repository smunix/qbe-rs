//! Global value numbering, algebraic simplification, constant propagation, and branch folding (`gvn.c`).

use std::collections::HashMap;

use qbe_ir::{
    BlkId, CfgInfo, Cls, CompileError, Con, DebugCtx, DebugFlags, DomInfo, Fn, Idx, Ins, InsIdx,
    Jmp, JmpKind, Op, Ref, UseInfo, UseSite, ValCls, print_fn,
};

use crate::cfg::{dom, fillcfg, fillloop, reaches_not_via};
use crate::copy::{copyref, narrowpars, phicopyref};
use crate::fold::{foldint, foldref};
use crate::gcm::pinned;
use crate::ssa::{filluse, ssacheck};

#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
struct GvnKey {
    op: Op,
    cls: ValCls,
    arg: [Ref; 2],
}

#[inline]
const fn use_site_blk(site: UseSite) -> BlkId {
    match site {
        UseSite::Phi(bid, _) | UseSite::Ins(bid, _) | UseSite::Jmp(bid) => bid,
    }
}

#[inline]
const fn ref_sort_key(r: Ref) -> (i8, u32) {
    match r {
        Ref::None => (-1, 0),
        Ref::Tmp(t) => (0, t.as_u32()),
        Ref::Con(c) => (1, c.as_u32()),
        Ref::Int(v) => (2, (v as u32) & 0x1fff_ffff),
        Ref::Type(t) => (3, t.as_u32()),
        Ref::Slot(s) => (4, (s as u32) & 0x1fff_ffff),
        Ref::Call(c) => (5, c),
        Ref::Mem(m) => (6, m.as_u32()),
    }
}

fn replaceuse(fn_: &mut Fn, uses: &mut UseInfo, site: UseSite, r1: Ref, r2: Ref) {
    match site {
        UseSite::Phi(bid, pidx) => {
            fn_.blks[bid].phis[pidx.as_usize()]
                .args
                .iter_mut()
                .for_each(|(_, arg)| {
                    if *arg == r1 {
                        *arg = r2;
                    }
                });
            if let Some(t2) = r2.as_tmp() {
                uses.add_use(t2, UseSite::Phi(bid, pidx));
            }
        }
        UseSite::Ins(bid, iidx) => {
            let ins = &mut fn_.blks[bid].ins[iidx.as_usize()];
            ins.arg.iter_mut().for_each(|arg| {
                if *arg == r1 {
                    *arg = r2;
                }
            });
            if let Some(t2) = r2.as_tmp() {
                uses.add_use(t2, UseSite::Ins(bid, iidx));
            }
        }
        UseSite::Jmp(bid) => {
            if fn_.blks[bid].jmp.arg == r1 {
                fn_.blks[bid].jmp.arg = r2;
            }
            if let Some(t2) = r2.as_tmp() {
                uses.add_use(t2, UseSite::Jmp(bid));
            }
        }
    }
}

fn replaceuses(fn_: &mut Fn, uses: &mut UseInfo, r1: Ref, r2: Ref) {
    if r1 == r2 {
        return;
    }
    let Some(t1) = r1.as_tmp() else {
        return;
    };
    let old_uses = uses
        .tmps
        .get_mut(t1)
        .map(|entry| {
            entry.nuse = 0;
            std::mem::take(&mut entry.uses)
        })
        .unwrap_or_default();
    old_uses
        .into_iter()
        .for_each(|site| replaceuse(fn_, uses, site, r1, r2));
}

fn dedupphi(fn_: &mut Fn, bid: BlkId, dom_info: &DomInfo, uses: &mut UseInfo, con01: [Ref; 2]) {
    let nphis = fn_.blks[bid].phis.len();
    (0..nphis).for_each(|phi_idx| {
        if fn_.blks[bid].phis[phi_idx].is_dead() {
            return;
        }
        let r = phicopyref(fn_, bid, phi_idx, dom_info, uses, con01);
        if r != Ref::None {
            let pto = fn_.blks[bid].phis[phi_idx].to;
            replaceuses(fn_, uses, pto, r);
            // Tombstone in place so `UseSite::Phi(_, PhiIdx)` handles stay valid during the epoch.
            fn_.blks[bid].phis[phi_idx].to = Ref::None;
        }
    });
}

fn normins(fn_: &mut Fn, ins: &mut Ins) {
    [0usize, 1usize].into_iter().for_each(|n| {
        // Only narrow 32-bit operand classes (`Kw`/`Ks`), leaving `Kl`/`Kd`/`Kx` untouched.
        if matches!(ins.arg_cls(n), Cls::Kw | Cls::Ks)
            && let Some(v) = fn_.is_con_bits(ins.arg[n])
            && (v & 0xffff_ffff) != v
        {
            ins.arg[n] = Ref::Con(fn_.get_con(v & 0xffff_ffff));
        }
    });

    if ins.op.flags().commutes() && ref_sort_key(ins.arg[0]) > ref_sort_key(ins.arg[1]) {
        ins.arg.swap(0, 1);
    }
}

fn negcon(cls: ValCls, c: &Con) -> Option<Con> {
    foldint(Op::Sub, cls == ValCls::Kl, &Con::int(0), c)
}

fn assoccon(fn_: &mut Fn, bid: BlkId, iidx: InsIdx, uses: &mut UseInfo) {
    let i1 = fn_.blks[bid].ins[iidx.as_usize()];
    let mut op = if i1.op == Op::Sub { Op::Add } else { i1.op };

    if !op.flags().assoc() || i1.cls.kbase() != 0 {
        return;
    }
    let (Some(t2), Some(c1_id)) = (i1.arg[0].as_tmp(), i1.arg[1].as_con()) else {
        return;
    };
    let Some((d_bid, d_iidx)) = uses.tmps.get(t2).and_then(|u| u.def) else {
        return;
    };
    let i2 = fn_.blks[d_bid].ins[d_iidx.as_usize()];
    let i2_op = if i2.op == Op::Sub { Op::Add } else { i2.op };
    let Some(c2_id) = i2.arg[1].as_con() else {
        return;
    };
    if op != i2_op {
        return;
    }

    debug_assert_eq!(i2.cls.kbase(), 0);
    debug_assert!(i2.cls.is_wide() >= i1.cls.is_wide());

    let mut c1 = fn_.cons[c1_id];
    let mut c2 = fn_.cons[c2_id];
    if i1.op == Op::Sub {
        let Some(nc) = negcon(i1.cls, &c1) else {
            return;
        };
        c1 = nc;
    }
    if i2.op == Op::Sub {
        let Some(nc) = negcon(i2.cls, &c2) else {
            return;
        };
        c2 = nc;
    }
    let Some(mut c) = foldint(op, i1.cls == ValCls::Kl, &c1, &c2) else {
        return;
    };

    if op == Op::Add
        && let Con::Bits { bits, .. } = c
        && ((i1.cls == ValCls::Kl && (bits as i64) < 0)
            || (i1.cls == ValCls::Kw && (bits as i32) < 0))
    {
        c = negcon(i1.cls, &c).expect("negating bit constant cannot fail");
        op = Op::Sub;
    }

    let new_con = Ref::Con(fn_.new_con(c));
    let target = &mut fn_.blks[bid].ins[iidx.as_usize()];
    target.op = op;
    target.arg[0] = i2.arg[0];
    target.arg[1] = new_con;
    if let Some(a0_tmp) = i2.arg[0].as_tmp() {
        uses.add_use(a0_tmp, UseSite::Ins(bid, iidx));
    }
}

fn killins(fn_: &mut Fn, bid: BlkId, iidx: InsIdx, uses: &mut UseInfo, r: Ref) {
    let to = fn_.blks[bid].ins[iidx.as_usize()].to;
    replaceuses(fn_, uses, to, r);
    fn_.blks[bid].ins[iidx.as_usize()] = Ins::nop();
}

#[allow(clippy::too_many_arguments)]
fn dedupins(
    fn_: &mut Fn,
    bid: BlkId,
    iidx: InsIdx,
    dom_info: &DomInfo,
    uses: &mut UseInfo,
    gvntbl: &mut HashMap<GvnKey, (BlkId, InsIdx)>,
    con01: [Ref; 2],
) -> Result<(), CompileError> {
    let mut ins = fn_.blks[bid].ins[iidx.as_usize()];
    normins(fn_, &mut ins);
    fn_.blks[bid].ins[iidx.as_usize()] = ins;
    if ins.op == Op::Nop || pinned(&ins) {
        return Ok(());
    }

    debug_assert_ne!(ins.op, Op::Sel0);
    debug_assert_ne!(ins.to, Ref::None);

    assoccon(fn_, bid, iidx, uses);
    let ins = fn_.blks[bid].ins[iidx.as_usize()];

    let r = copyref(fn_, bid, &ins, dom_info, uses, con01);
    if r != Ref::None {
        killins(fn_, bid, iidx, uses, r);
        return Ok(());
    }
    let r = foldref(fn_, &ins)?;
    if r != Ref::None {
        killins(fn_, bid, iidx, uses, r);
        return Ok(());
    }

    let key = GvnKey {
        op: ins.op,
        cls: ins.cls,
        arg: ins.arg,
    };
    if let Some(&(orig_bid, orig_iidx)) = gvntbl.get(&key) {
        let orig_to = fn_.blks[orig_bid].ins[orig_iidx.as_usize()].to;
        killins(fn_, bid, iidx, uses, orig_to);
    } else {
        gvntbl.insert(key, (bid, iidx));
    }
    Ok(())
}

fn cmpeqz(fn_: &Fn, uses: &UseInfo, r: Ref) -> Option<(Ref, Cls, bool)> {
    let tid = r.as_tmp()?;
    let (db, di) = uses.tmps.get(tid)?.def?;
    let ins = &fn_.blks[db].ins[di.as_usize()];
    let flags = ins.op.flags();
    if flags.cmp_eq_wl() && ins.arg[1] == Ref::CON_Z {
        Some((ins.arg[0], ins.arg_cls(0), flags.eq_val_one()))
    } else {
        None
    }
}

fn branchdom(fn_: &Fn, dom_info: &DomInfo, bif: BlkId, bbr1: BlkId, bbr2: BlkId, b: BlkId) -> bool {
    debug_assert_eq!(fn_.blks[bif].jmp.kind, JmpKind::Jnz);
    b != bif && dom(bbr1, b, fn_, dom_info) && !reaches_not_via(fn_, bbr2, b, bif)
}

fn domzero(fn_: &Fn, dom_info: &DomInfo, d: BlkId, b: BlkId) -> Option<bool> {
    let (s1, s2) = (fn_.blks[d].s1?, fn_.blks[d].s2?);
    if branchdom(fn_, dom_info, d, s1, s2, b) {
        Some(false)
    } else if branchdom(fn_, dom_info, d, s2, s1, b) {
        Some(true)
    } else {
        None
    }
}

/// Infers whether `r` is known zero (`Some(true)`) or non-zero (`Some(false)`) from a dominating `jnz` (`gvn.c:zeroval`).
pub fn zeroval(
    fn_: &Fn,
    b: BlkId,
    r: Ref,
    cls: Cls,
    dom_info: &DomInfo,
    uses: &UseInfo,
) -> Option<bool> {
    std::iter::successors(dom_info.idom[b], |&d| dom_info.idom[d]).find_map(|d| {
        if fn_.blks[d].jmp.kind != JmpKind::Jnz {
            return None;
        }
        let jarg = fn_.blks[d].jmp.arg;
        if r == jarg
            && cls == Cls::Kw
            && let Some(z) = domzero(fn_, dom_info, d, b)
        {
            return Some(z);
        }
        if let Some((arg, cls1, eqval)) = cmpeqz(fn_, uses, jarg)
            && r == arg
            && cls == cls1
            && let Some(z) = domzero(fn_, dom_info, d, b)
        {
            return Some(z ^ eqval);
        }
        None
    })
}

fn usecls(fn_: &Fn, site: UseSite, r: Ref, cls: Cls) -> Cls {
    match site {
        UseSite::Ins(ub, ui) => {
            let ins = &fn_.blks[ub].ins[ui.as_usize()];
            let mut k = Cls::Kx;
            if ins.arg[0] == r {
                k = ins.arg_cls(0);
            }
            if ins.arg[1] == r && (k == Cls::Kx || !k.is_wide()) {
                k = ins.arg_cls(1);
            }
            if k == Cls::Kx { cls } else { k }
        }
        UseSite::Phi(ub, up) => {
            let p = &fn_.blks[ub].phis[up.as_usize()];
            if p.is_dead() { cls } else { p.cls.as_cls() }
        }
        UseSite::Jmp(_) => Cls::Kw,
    }
}

#[allow(clippy::too_many_arguments)]
fn propjnz0(
    fn_: &mut Fn,
    cfg: &CfgInfo,
    dom_info: &DomInfo,
    uses: &mut UseInfo,
    bif: BlkId,
    s0: BlkId,
    snon0: BlkId,
    r: Ref,
    cls: Cls,
) {
    if cfg.preds[s0].len() != 1 {
        return;
    }
    let Some(tid) = r.as_tmp() else {
        return;
    };
    let sites = uses.tmps.get(tid).map_or_else(Vec::new, |u| u.uses.clone());
    sites.into_iter().for_each(|site| {
        let ub = use_site_blk(site);
        if usecls(fn_, site, r, cls) == cls && branchdom(fn_, dom_info, bif, s0, snon0, ub) {
            replaceuse(fn_, uses, site, r, Ref::CON_Z);
        }
    });
}

fn dedupjmp(fn_: &mut Fn, cfg: &CfgInfo, dom_info: &DomInfo, uses: &mut UseInfo, b: BlkId) {
    if fn_.blks[b].jmp.kind != JmpKind::Jnz {
        return;
    }
    let (Some(s1), Some(s2)) = (fn_.blks[b].s1, fn_.blks[b].s2) else {
        return;
    };
    let jarg = fn_.blks[b].jmp.arg;
    propjnz0(fn_, cfg, dom_info, uses, b, s2, s1, jarg, Cls::Kw);
    if let Some((arg, cls, eqval)) = cmpeqz(fn_, uses, jarg) {
        let ps = [s1, s2];
        propjnz0(
            fn_,
            cfg,
            dom_info,
            uses,
            b,
            ps[usize::from(!eqval)],
            ps[usize::from(eqval)],
            arg,
            cls,
        );
    }

    let jarg = fn_.blks[b].jmp.arg;
    let (collapse, take_s2) = if s1 == s2 {
        (true, false)
    } else if let Some(v) = fn_.is_con_bits(jarg) {
        (true, v == 0)
    } else if let Some(z) = zeroval(fn_, b, jarg, Cls::Kw, dom_info, uses) {
        (true, z)
    } else {
        (false, false)
    };

    if collapse {
        if take_s2 {
            fn_.blks[b].s1 = Some(s2);
        }
        fn_.blks[b].s2 = None;
        fn_.blks[b].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
    }
}

fn rebuildcfg(fn_: &mut Fn, gvntbl: &HashMap<GvnKey, (BlkId, InsIdx)>) {
    let old_rpo = fn_.rpo.clone();
    let _ = fillcfg(fn_, None);

    let start = fn_.start;
    let hoisted: Vec<Ins> = old_rpo
        .into_iter()
        .filter(|&bid| fn_.blks[bid].rpo_id.is_none())
        .flat_map(|bid| {
            debug_assert_ne!(bid, start);
            fn_.blks[bid]
                .ins
                .iter()
                .enumerate()
                .filter_map(|(idx, &ins)| {
                    if ins.op == Op::Nop || ins.op.flags().pinned() {
                        return None;
                    }
                    let key = GvnKey {
                        op: ins.op,
                        cls: ins.cls,
                        arg: ins.arg,
                    };
                    (gvntbl.get(&key) == Some(&(bid, InsIdx::from_index(idx)))).then_some(ins)
                })
                .collect::<Vec<_>>()
        })
        .collect();

    // Hoisted canonical ops may temporarily break SSA until `gcm` reschedules them.
    fn_.blks[start].ins.extend(hoisted);
}

/// Runs global value numbering, algebraic/constant folding, and dead-branch elimination (`gvn.c:gvn`).
pub fn gvn(
    fn_: &mut Fn,
    cfg: &CfgInfo,
    dom: &DomInfo,
    uses: &mut UseInfo,
    dbg: Option<&mut DebugCtx<'_>>,
) -> Result<(), CompileError> {
    let con01 = [Ref::Con(fn_.get_con(0)), Ref::Con(fn_.get_con(1))];

    let loops = fillloop(fn_, cfg);
    narrowpars(fn_, &loops, uses);
    *uses = filluse(fn_, cfg);
    ssacheck(fn_, cfg, dom, uses)?;

    let nins: usize = fn_.rpo.iter().map(|&bid| fn_.blks[bid].ins.len()).sum();
    let mut gvntbl: HashMap<GvnKey, (BlkId, InsIdx)> = HashMap::with_capacity(nins + nins / 2);

    let rpo_snap = fn_.rpo.clone();
    rpo_snap
        .iter()
        .copied()
        .try_for_each(|bid| -> Result<(), CompileError> {
            dedupphi(fn_, bid, dom, uses, con01);
            let blk_nins = fn_.blks[bid].ins.len();
            (0..blk_nins).try_for_each(|idx| {
                dedupins(
                    fn_,
                    bid,
                    InsIdx::from_index(idx),
                    dom,
                    uses,
                    &mut gvntbl,
                    con01,
                )
            })?;
            dedupjmp(fn_, cfg, dom, uses, bid);
            Ok(())
        })?;

    // Compact tombstoned phis at `UseInfo` epoch end before `rebuildcfg` invokes `fillcfg`.
    rpo_snap.iter().copied().for_each(|bid| {
        fn_.blks[bid].phis.retain(|p| !p.is_dead());
    });

    rebuildcfg(fn_, &gvntbl);

    if let Some(ctx) = dbg
        && ctx.is_enabled(DebugFlags::G)
    {
        let _ = writeln!(ctx.out, "\n> After GVN:");
        let _ = print_fn(fn_, ctx.interner, ctx.out);
    }

    Ok(())
}
