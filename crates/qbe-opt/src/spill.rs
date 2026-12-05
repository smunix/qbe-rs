//! Spill cost estimation and Braun-Hack SSA spilling (`spill.c`).

use itertools::Itertools;
use qbe_ir::{
    Addr, BitSet, BlkId, CfgInfo, Cls, CompileError, DebugCtx, DebugFlags, Fn, Idx, IndexVec, Ins,
    InsBuf, LiveInfo, LoopInfo, MemId, N_ALIGN, Op, Ref, RegInfo, RegLiveInfo, TMP0, TargetSpec,
    Tmp, TmpId, ValCls, print_fn,
};

use crate::cfg::loopiter;
use crate::live::{clear_mask_bits, dumpts, kbase, liveon, low64_mask, set_mask_bits};
use crate::ssa::phicls;

fn tmpuse(r: Ref, loop_w: u32, mems: &IndexVec<MemId, Addr>, tmps: &mut IndexVec<TmpId, Tmp>) {
    match r {
        Ref::Mem(mid) => {
            let ma = mems[mid];
            tmpuse(ma.base, loop_w, mems, tmps);
            tmpuse(ma.index, loop_w, mems, tmps);
        }
        Ref::Tmp(tid) if tid.as_u32() >= TMP0 => {
            tmps[tid].cost = tmps[tid].cost.saturating_add(loop_w);
        }
        _ => {}
    }
}

/// Aggregates loop-header liveness summaries and computes loop-weighted spill costs (`spill.c:fillcost`).
pub fn fillcost(
    fn_: &mut Fn,
    cfg: &CfgInfo,
    loop_info: &LoopInfo,
    live: &mut LiveInfo,
    mut dbg: Option<&mut DebugCtx<'_>>,
) {
    loopiter(fn_, cfg, |hd, b| {
        if hd != b {
            let b_gen = live.gen_[b].clone();
            live.gen_[hd].union_with(&b_gen);
            let b_nlive = live.nlive[b];
            [0usize, 1usize].into_iter().for_each(|k| {
                if b_nlive[k] > live.nlive[hd][k] {
                    live.nlive[hd][k] = b_nlive[k];
                }
            });
        }
    });

    if let Some(ctx) = dbg.as_deref_mut()
        && ctx.is_enabled(DebugFlags::S)
    {
        let _ = writeln!(ctx.out, "\n> Loop information:");
        fn_.rpo.iter().copied().for_each(|bid| {
            let b_rpo = fn_.blks[bid].rpo_id;
            let is_header = cfg.preds[bid]
                .iter()
                .copied()
                .any(|p| b_rpo <= fn_.blks[p].rpo_id);
            if is_header {
                let _ = write!(
                    ctx.out,
                    "\t{:<10} ({:3} {:3}) ",
                    fn_.blks[bid].name, live.nlive[bid][0], live.nlive[bid][1]
                );
                let _ = dumpts(&live.gen_[bid], &fn_.tmps, ctx.out);
            }
        });
    }

    fn_.tmps.iter_mut_enumerated().for_each(|(tid, tmp)| {
        tmp.cost = if tid.as_u32() < TMP0 { u32::MAX } else { 0 };
    });

    let mems = &fn_.mems;
    let blks = &fn_.blks;
    let tmps = &mut fn_.tmps;
    fn_.rpo.iter().copied().for_each(|bid| {
        let blk = &blks[bid];
        blk.phis
            .iter()
            .filter(|phi| !phi.is_dead())
            .for_each(|phi| {
                let to_tmp = phi.to.as_tmp();
                phi.args.iter().for_each(|&(pblk, arg)| {
                    let n = loop_info.weight.get(pblk).copied().unwrap_or(0).max(0) as u32;
                    if let Some(tp) = to_tmp
                        && tp.as_u32() >= TMP0
                    {
                        tmps[tp].cost = tmps[tp].cost.saturating_add(n);
                    }
                    tmpuse(arg, n, mems, tmps);
                });
            });

        let n = loop_info.weight.get(bid).copied().unwrap_or(0).max(0) as u32;
        blk.ins.iter().for_each(|ins| {
            tmpuse(ins.to, n, mems, tmps);
            tmpuse(ins.arg[0], n, mems, tmps);
            tmpuse(ins.arg[1], n, mems, tmps);
        });
        tmpuse(blk.jmp.arg, n, mems, tmps);
    });

    if let Some(ctx) = dbg
        && ctx.is_enabled(DebugFlags::S)
    {
        let _ = writeln!(ctx.out, "\n> Spill costs:");
        ((TMP0 as usize)..fn_.tmps.len()).for_each(|n| {
            let t = &fn_.tmps[TmpId::from_index(n)];
            let _ = writeln!(ctx.out, "\t{:<10} {}", t.name, t.cost);
        });
        let _ = writeln!(ctx.out);
    }
}

#[inline]
fn regcpy(ins: &Ins) -> bool {
    ins.op == Op::Copy && ins.arg[0].is_reg()
}

#[inline]
fn rsave_mask(rsave: &[u8]) -> u64 {
    rsave.iter().copied().fold(0u64, |acc, r| acc | (1u64 << r))
}

fn sethint(u: &BitSet, r: u64, tmps: &mut IndexVec<TmpId, Tmp>) {
    u.iter_ones().filter(|&t| t >= TMP0 as usize).for_each(|t| {
        let root = phicls(TmpId::from_index(t), tmps);
        tmps[root].hint.avoid |= r;
    });
}

fn store(r: Ref, slot: Option<i32>, tmps: &IndexVec<TmpId, Tmp>, buf: &mut InsBuf) {
    if let (Some(s), Some(tid)) = (slot, r.as_tmp()) {
        let op = match tmps[tid].cls {
            Cls::Kw => Op::Storew,
            Cls::Kl => Op::Storel,
            Cls::Ks => Op::Stores,
            Cls::Kd => Op::Stored,
            _ => Op::Storew,
        };
        buf.emit(Ins::new(op, ValCls::Kw, Ref::None, r, Ref::Slot(s)));
    }
}

fn merge(
    u: &mut BitSet,
    bu: BlkId,
    v: &BitSet,
    bv: BlkId,
    loop_info: &LoopInfo,
    tmps: &IndexVec<TmpId, Tmp>,
) {
    let wu = loop_info.weight.get(bu).copied().unwrap_or(0);
    let wv = loop_info.weight.get(bv).copied().unwrap_or(0);
    if wu <= wv {
        u.union_with(v);
    } else {
        v.iter_ones().for_each(|t| {
            if tmps[TmpId::from_index(t)].slot.is_none() {
                u.set(t);
            }
        });
    }
}

struct SpillCtx {
    locs: i32,
    slot4: i32,
    slot8: i32,
    mask: [BitSet; 2],
    reg_info: RegInfo,
}

impl SpillCtx {
    fn new(fn_: &Fn, reg_info: RegInfo) -> Self {
        let ntmp = fn_.tmps.len();
        let fpr_start = usize::from(reg_info.fpr0);
        let fpr_end = fpr_start + usize::from(reg_info.nfpr);
        let mut mask = [BitSet::new(ntmp), BitSet::new(ntmp)];

        (0..ntmp).for_each(|t| {
            let k = if t >= TMP0 as usize {
                kbase(fn_.tmps[TmpId::from_index(t)].cls)
            } else if (fpr_start..fpr_end).contains(&t) {
                1
            } else {
                0
            };
            mask[k].set(t);
        });

        Self {
            locs: fn_.slot,
            slot4: 0,
            slot8: 0,
            mask,
            reg_info,
        }
    }

    fn slot(&mut self, tid: TmpId, tmps: &mut IndexVec<TmpId, Tmp>) -> Result<Ref, CompileError> {
        if tid.as_u32() < TMP0 {
            return Err(CompileError::Internal {
                pass: "spill",
                message: format!("cannot spill physical register R{}", tid.as_u32()),
            });
        }
        if let Some(s) = tmps[tid].slot {
            return Ok(Ref::Slot(s));
        }
        // Packing 4-byte holes alongside 8-byte slots assumes 4-byte slot units (`N_ALIGN == 3`).
        debug_assert_eq!(N_ALIGN, 3);
        let s = if tmps[tid].cls.is_wide() {
            let s = self.slot8;
            if self.slot4 == self.slot8 {
                self.slot4 += 2;
            }
            self.slot8 += 2;
            s
        } else {
            let s = self.slot4;
            if self.slot4 == self.slot8 {
                self.slot8 += 2;
                self.slot4 += 1;
            } else {
                self.slot4 = self.slot8;
            }
            s
        };
        let s = s + self.locs;
        tmps[tid].slot = Some(s);
        Ok(Ref::Slot(s))
    }

    fn limit(
        &mut self,
        b: &mut BitSet,
        k: i32,
        fst: Option<&BitSet>,
        tmps: &mut IndexVec<TmpId, Tmp>,
    ) -> Result<(), CompileError> {
        let nt = b.count_ones() as i32;
        if nt <= k {
            return Ok(());
        }
        let tarr: Vec<usize> = b
            .iter_ones()
            .sorted_by(|&a, &b| {
                fst.map_or(std::cmp::Ordering::Equal, |f| {
                    f.contains(b).cmp(&f.contains(a))
                })
                .then_with(|| {
                    tmps[TmpId::from_index(b)]
                        .cost
                        .cmp(&tmps[TmpId::from_index(a)].cost)
                })
            })
            .collect();
        b.clear_all();

        let keep = (k.max(0) as usize).min(tarr.len());
        tarr[..keep].iter().copied().for_each(|t| b.set(t));
        tarr[keep..]
            .iter()
            .copied()
            .try_for_each(|t| self.slot(TmpId::from_index(t), tmps).map(|_| ()))
    }

    fn limit2(
        &mut self,
        b1: &mut BitSet,
        k1: i32,
        k2: i32,
        fst: Option<&BitSet>,
        tmps: &mut IndexVec<TmpId, Tmp>,
    ) -> Result<(), CompileError> {
        let mut b2 = b1.clone();
        b1.intersect_with(&self.mask[0]);
        b2.intersect_with(&self.mask[1]);
        self.limit(b1, i32::from(self.reg_info.ngpr) - k1, fst, tmps)?;
        self.limit(&mut b2, i32::from(self.reg_info.nfpr) - k2, fst, tmps)?;
        b1.union_with(&b2);
        Ok(())
    }

    fn reloads(
        &mut self,
        u: &BitSet,
        v: &BitSet,
        tmps: &mut IndexVec<TmpId, Tmp>,
        buf: &mut InsBuf,
    ) -> Result<(), CompileError> {
        u.iter_ones()
            .filter(|&t| t >= TMP0 as usize && !v.contains(t))
            .try_for_each(|t| -> Result<(), CompileError> {
                let tid = TmpId::from_index(t);
                let cls = ValCls::try_from(tmps[tid].cls).unwrap_or(ValCls::Kw);
                let s = self.slot(tid, tmps)?;
                buf.emit(Ins::new(Op::Load, cls, Ref::Tmp(tid), s, Ref::None));
                Ok(())
            })
    }

    fn apply_call_clobbers<T: TargetSpec>(
        &mut self,
        call_ref: Ref,
        u: &BitSet,
        v: &mut BitSet,
        tmps: &mut IndexVec<TmpId, Tmp>,
        target: &T,
        buf: &mut InsBuf,
    ) -> Result<(), CompileError> {
        if call_ref.as_call().is_some() {
            let (ret_mask, _) = target.ret_regs(call_ref);
            clear_mask_bits(v, ret_mask);
        }
        self.limit2(
            v,
            i32::from(self.reg_info.nrsave[0]),
            i32::from(self.reg_info.nrsave[1]),
            None,
            tmps,
        )?;
        let r = rsave_mask(self.reg_info.rsave);
        if call_ref.as_call().is_some() {
            let (arg_mask, _) = target.arg_regs(call_ref);
            set_mask_bits(v, arg_mask);
        }
        sethint(v, r, tmps);
        self.reloads(u, v, tmps, buf)
    }

    fn dopm<T: TargetSpec>(
        &mut self,
        old_ins: &[Ins],
        idx: usize,
        v: &mut BitSet,
        tmps: &mut IndexVec<TmpId, Tmp>,
        target: &T,
        buf: &mut InsBuf,
    ) -> Result<(usize, bool), CompileError> {
        let i1 = idx + 1;
        let mut i = i1;
        // §6 Loop Justification #6: reverse instruction cursor with (i - 1) regcpy/Ocall lookahead.
        while i > 0 && regcpy(&old_ins[i - 1]) {
            i -= 1;
            let ins = old_ins[i];
            if let Some(t) = ins.to.as_tmp()
                && v.contains(t.index())
            {
                v.clear(t.index());
                store(ins.to, tmps[t].slot, tmps, buf);
            }
            if let Some(arg0) = ins.arg[0].as_tmp() {
                v.set(arg0.index());
            }
        }
        let u = v.clone();
        let handled_call = if i > 0 && old_ins[i - 1].op == Op::Call {
            self.apply_call_clobbers(old_ins[i - 1].arg[1], &u, v, tmps, target, buf)?;
            true
        } else {
            self.limit2(v, 0, 0, None, tmps)?;
            let r = low64_mask(v);
            sethint(v, r, tmps);
            self.reloads(&u, v, tmps, buf)?;
            false
        };
        old_ins[i..i1].iter().rev().for_each(|&ins| buf.emit(ins));
        Ok((i, handled_call))
    }
}

/// Inserts spill/reload code and consumes `LiveInfo` into post-spill `RegLiveInfo` (`spill.c:spill`).
pub fn spill<T: TargetSpec>(
    fn_: &mut Fn,
    _cfg: &CfgInfo,
    mut live: LiveInfo,
    loop_info: &LoopInfo,
    target: &T,
    dbg: Option<&mut DebugCtx<'_>>,
) -> Result<RegLiveInfo, CompileError> {
    let reg_info = target.reg_info();
    let mut ctx = SpillCtx::new(fn_, reg_info);
    let ntmp = fn_.tmps.len();
    let rpo_rev: Vec<BlkId> = fn_.rpo.iter().rev().copied().collect();

    rpo_rev
        .into_iter()
        .try_for_each(|bid| -> Result<(), CompileError> {
            let mut v = BitSet::new(ntmp);
            let s1 = fn_.blks[bid].s1;
            let s2 = fn_.blks[bid].s2;
            let b_rpo = fn_.blks[bid].rpo_id;

            let mut hd: Option<BlkId> = None;
            if let Some(b1) = s1
                && fn_.blks[b1].rpo_id <= b_rpo
            {
                hd = Some(b1);
            }
            if let Some(b2) = s2
                && fn_.blks[b2].rpo_id <= b_rpo
                && hd.is_none_or(|h| fn_.blks[b2].rpo_id >= fn_.blks[h].rpo_id)
            {
                hd = Some(b2);
            }

            if let Some(hd_id) = hd {
                set_mask_bits(&mut live.gen_[hd_id], reg_info.rglob);
                [0usize, 1usize]
                    .into_iter()
                    .try_for_each(|k| -> Result<(), CompileError> {
                        let n = if k == 0 {
                            i32::from(reg_info.ngpr)
                        } else {
                            i32::from(reg_info.nfpr)
                        };
                        let mut u = live.out_[bid].clone();
                        u.intersect_with(&ctx.mask[k]);
                        let mut w = u.clone();
                        u.intersect_with(&live.gen_[hd_id]);
                        w.diff_with(&live.gen_[hd_id]);
                        if (u.count_ones() as i32) < n {
                            let j = w.count_ones() as i32;
                            let l = live.nlive[hd_id][k];
                            ctx.limit(&mut w, n - (l - j), None, &mut fn_.tmps)?;
                            u.union_with(&w);
                        } else {
                            ctx.limit(&mut u, n, None, &mut fn_.tmps)?;
                        }
                        v.union_with(&u);
                        Ok(())
                    })?;
            } else if let Some(s1_id) = s1 {
                let mut w = BitSet::new(ntmp);
                liveon(
                    &mut w,
                    bid,
                    s1_id,
                    fn_,
                    &live.in_,
                    Some(&mut live.gen_[bid]),
                );
                merge(&mut v, bid, &w, s1_id, loop_info, &fn_.tmps);
                if let Some(s2_id) = s2 {
                    let mut u = BitSet::new(ntmp);
                    liveon(
                        &mut u,
                        bid,
                        s2_id,
                        fn_,
                        &live.in_,
                        Some(&mut live.gen_[bid]),
                    );
                    merge(&mut v, bid, &u, s2_id, loop_info, &fn_.tmps);
                    w.intersect_with(&u);
                }
                ctx.limit2(&mut v, 0, 0, Some(&w), &mut fn_.tmps)?;
            } else {
                v.copy_from(&live.out_[bid]);
                if fn_.blks[bid].jmp.arg.as_call().is_some() {
                    let (rmask, _) = target.ret_regs(fn_.blks[bid].jmp.arg);
                    set_mask_bits(&mut v, rmask);
                }
            }

            if let Some(t) = fn_.blks[bid].jmp.arg.as_tmp() {
                debug_assert_eq!(kbase(fn_.tmps[t].cls), 0);
                v.set(t.index());
                ctx.limit2(&mut v, 0, 0, None, &mut fn_.tmps)?;
                if !v.contains(t.index()) {
                    fn_.blks[bid].jmp.arg = ctx.slot(t, &mut fn_.tmps)?;
                }
            }

            live.out_[bid]
                .iter_ones()
                .filter(|&t| t >= TMP0 as usize && !v.contains(t))
                .try_for_each(|t| ctx.slot(TmpId::from_index(t), &mut fn_.tmps).map(|_| ()))?;
            live.out_[bid].copy_from(&v);

            let mut old_ins = std::mem::take(&mut fn_.blks[bid].ins);
            let mut buf = InsBuf::with_capacity(old_ins.len() + 8);
            let mut w = BitSet::new(ntmp);
            let mut idx = old_ins.len();
            let mut next_call_handled = false;

            // §6 Loop Justification #6: reverse instruction cursor handling regcpy clusters and bare Op::Call.
            while idx > 0 {
                idx -= 1;
                if regcpy(&old_ins[idx]) {
                    let (new_idx, handled) =
                        ctx.dopm(&old_ins, idx, &mut v, &mut fn_.tmps, target, &mut buf)?;
                    idx = new_idx;
                    next_call_handled = handled;
                    continue;
                }

                // Defensively apply call clobbers when zero regcpy instructions follow Op::Call.
                if old_ins[idx].op == Op::Call && !next_call_handled {
                    let u = v.clone();
                    ctx.apply_call_clobbers(
                        old_ins[idx].arg[1],
                        &u,
                        &mut v,
                        &mut fn_.tmps,
                        target,
                        &mut buf,
                    )?;
                }
                next_call_handled = false;

                let ins = &mut old_ins[idx];
                w.clear_all();
                if ins.to != Ref::None {
                    let t = ins.to.as_tmp().ok_or_else(|| CompileError::Internal {
                        pass: "spill",
                        message: format!("expected temporary destination, found {:?}", ins.to),
                    })?;
                    if v.contains(t.index()) {
                        v.clear(t.index());
                    } else {
                        if t.as_u32() < TMP0 {
                            return Err(CompileError::Internal {
                                pass: "spill",
                                message: format!("dead physical register R{}", t.as_u32()),
                            });
                        }
                        v.set(t.index());
                        w.set(t.index());
                    }
                }

                let mut j = i32::from(target.mem_args(ins.op));
                ins.arg.into_iter().for_each(|arg| {
                    if arg.as_mem().is_some() {
                        j -= 1;
                    }
                });

                let mut lvarg = [false; 2];
                (0..2usize).for_each(|n| match ins.arg[n] {
                    Ref::Mem(mid) => {
                        let m = fn_.mems[mid];
                        if let Some(bt) = m.base.as_tmp() {
                            v.set(bt.index());
                            w.set(bt.index());
                        }
                        if let Some(it) = m.index.as_tmp() {
                            v.set(it.index());
                            w.set(it.index());
                        }
                    }
                    Ref::Tmp(t) => {
                        lvarg[n] = v.contains(t.index());
                        v.set(t.index());
                        if j <= 0 {
                            w.set(t.index());
                        }
                        j -= 1;
                    }
                    _ => {}
                });

                let mut u = v.clone();
                ctx.limit2(&mut v, 0, 0, Some(&w), &mut fn_.tmps)?;
                (0..2usize).try_for_each(|n| -> Result<(), CompileError> {
                    if let Some(t) = ins.arg[n].as_tmp()
                        && !v.contains(t.index())
                    {
                        if !lvarg[n] {
                            u.clear(t.index());
                        }
                        ins.arg[n] = ctx.slot(t, &mut fn_.tmps)?;
                    }
                    Ok(())
                })?;

                ctx.reloads(&u, &v, &mut fn_.tmps, &mut buf)?;
                if let Some(t) = ins.to.as_tmp() {
                    store(ins.to, fn_.tmps[t].slot, &fn_.tmps, &mut buf);
                    if t.as_u32() >= TMP0 {
                        v.clear(t.index());
                    }
                }
                buf.emit(*ins);
                let r = low64_mask(&v);
                if r != 0 {
                    sethint(&v, r, &mut fn_.tmps);
                }
            }

            if bid == fn_.start {
                debug_assert_eq!(low64_mask(&v), reg_info.rglob | fn_.reg);
            } else {
                debug_assert_eq!(low64_mask(&v), reg_info.rglob);
            }

            fn_.blks[bid]
                .phis
                .iter_mut()
                .filter(|phi| !phi.is_dead())
                .try_for_each(|phi| -> Result<(), CompileError> {
                    let t = phi.to.as_tmp().ok_or_else(|| CompileError::Internal {
                        pass: "spill",
                        message: format!(
                            "expected temporary destination on phi, found {:?}",
                            phi.to
                        ),
                    })?;
                    if v.contains(t.index()) {
                        v.clear(t.index());
                        store(phi.to, fn_.tmps[t].slot, &fn_.tmps, &mut buf);
                    } else if live.in_[bid].contains(t.index()) {
                        phi.to = ctx.slot(t, &mut fn_.tmps)?;
                    }
                    Ok(())
                })?;

            live.in_[bid].copy_from(&v);
            fn_.blks[bid].ins = buf.finish();
            Ok(())
        })?;

    // Pad the even spill-slot count to a 16-byte boundary in 4-byte slot units (`N_ALIGN == 3`) so locals below the spill area keep 16-byte alignment (`spill.c:517-520`).
    debug_assert_eq!(N_ALIGN, 3);
    ctx.slot8 += ctx.slot8 & 3;
    fn_.slot += ctx.slot8;

    if let Some(ctx_dbg) = dbg
        && ctx_dbg.is_enabled(DebugFlags::S)
    {
        let _ = writeln!(ctx_dbg.out, "\n> Block information:");
        fn_.rpo.iter().copied().for_each(|bid| {
            let w = loop_info.weight.get(bid).copied().unwrap_or(0);
            let _ = write!(ctx_dbg.out, "\t{:<10} ({:5}) ", fn_.blks[bid].name, w);
            let _ = dumpts(&live.out_[bid], &fn_.tmps, ctx_dbg.out);
        });
        let _ = writeln!(ctx_dbg.out, "\n> After spilling:");
        let _ = print_fn(fn_, ctx_dbg.interner, ctx_dbg.out);
    }

    Ok(live.into_reg_live())
}
