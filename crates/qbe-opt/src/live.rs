//! Backward liveness analysis and register-pressure tracking (`live.c`).

use std::io::{self, Write};

use qbe_ir::{
    BitSet, BlkId, CfgInfo, Cls, DebugCtx, DebugFlags, Fn, Idx, IndexVec, LiveInfo, Op, Ref,
    SecondaryMap, TMP0, TargetSpec, Tmp, TmpId,
};

#[inline]
pub(crate) fn kbase(cls: Cls) -> usize {
    cls.kbase().unwrap_or(0)
}

#[inline]
pub(crate) fn set_mask_bits(bs: &mut BitSet, mask: u64) {
    (0..64usize)
        .filter(|&bit| ((mask >> bit) & 1) != 0)
        .for_each(|bit| bs.set(bit));
}

#[inline]
pub(crate) fn clear_mask_bits(bs: &mut BitSet, mask: u64) {
    (0..64usize)
        .filter(|&bit| ((mask >> bit) & 1) != 0)
        .for_each(|bit| bs.clear(bit));
}

#[inline]
pub(crate) fn low64_mask(bs: &BitSet) -> u64 {
    bs.iter_ones()
        .take_while(|&bit| bit < 64)
        .fold(0u64, |acc, bit| acc | (1u64 << bit))
}

pub(crate) fn dumpts(
    bs: &BitSet,
    tmps: &IndexVec<TmpId, Tmp>,
    out: &mut (impl Write + ?Sized),
) -> io::Result<()> {
    write!(out, "[")?;
    bs.iter_ones()
        .filter(|&t| t >= TMP0 as usize)
        .try_for_each(|t| write!(out, " {}", tmps[TmpId::from_index(t)].name))?;
    writeln!(out, " ]")
}

/// Computes the set of temporaries live on edge `pred -> succ` (`live.c:liveon`).
pub(crate) fn liveon(
    dst: &mut BitSet,
    pred: BlkId,
    succ: BlkId,
    fn_: &Fn,
    in_map: &SecondaryMap<BlkId, BitSet>,
    mut gen_pred: Option<&mut BitSet>,
) {
    dst.copy_from(&in_map[succ]);
    fn_.blks[succ]
        .phis
        .iter()
        .filter(|phi| !phi.is_dead())
        .for_each(|phi| {
            if let Some(t) = phi.to.as_tmp() {
                dst.clear(t.index());
            }
        });
    fn_.blks[succ]
        .phis
        .iter()
        .filter(|phi| !phi.is_dead())
        .for_each(|phi| {
            phi.args.iter().for_each(|&(pblk, arg)| {
                if pblk == pred
                    && let Some(t) = arg.as_tmp()
                {
                    dst.set(t.index());
                    if let Some(gen_bs) = gen_pred.as_deref_mut() {
                        gen_bs.set(t.index());
                    }
                }
            });
        });
}

fn bset(
    r: Ref,
    in_bs: &mut BitSet,
    gen_bs: &mut BitSet,
    nlv: &mut [i32; 2],
    tmps: &IndexVec<TmpId, Tmp>,
) {
    let Some(t) = r.as_tmp() else {
        return;
    };
    gen_bs.set(t.index());
    if !in_bs.contains(t.index()) {
        nlv[kbase(tmps[t].cls)] += 1;
        in_bs.set(t.index());
    }
}

/// Core backward liveness solver shared by `filllive` and `ssa` (`live.c:filllive`).
pub(crate) fn filllive_internal<T: TargetSpec>(
    fn_: &Fn,
    _cfg: &CfgInfo,
    target: &T,
    dbg: Option<&mut DebugCtx<'_>>,
) -> LiveInfo {
    let nblks = fn_.blks.len();
    let ntmps = fn_.tmps.len();
    let reg_info = target.reg_info();

    let mut in_ = SecondaryMap::with_len(nblks, BitSet::new(ntmps));
    let mut out_ = SecondaryMap::with_len(nblks, BitSet::new(ntmps));
    let mut gen_ = SecondaryMap::with_len(nblks, BitSet::new(ntmps));
    let mut nlive = SecondaryMap::with_len(nblks, [0i32; 2]);

    let mut scratch_u = BitSet::new(ntmps);
    let mut scratch_v = BitSet::new(ntmps);

    let mut chg = true;
    let mut first = true;
    // §6 Loop Justification #2: iterative backward dataflow fixed-point over BitSet.
    while chg {
        // Force a second pass matching live.c:54-129 so back-edges propagate when rglob == 0.
        chg = first;
        first = false;

        fn_.rpo.iter().rev().copied().for_each(|bid| {
            let blk = &fn_.blks[bid];
            scratch_u.copy_from(&out_[bid]);

            if let Some(s1) = blk.s1 {
                liveon(&mut scratch_v, bid, s1, fn_, &in_, Some(&mut gen_[bid]));
                out_[bid].union_with(&scratch_v);
            }
            if let Some(s2) = blk.s2 {
                liveon(&mut scratch_v, bid, s2, fn_, &in_, Some(&mut gen_[bid]));
                out_[bid].union_with(&scratch_v);
            }
            if out_[bid] != scratch_u {
                chg = true;
            }

            let mut nlv = [0i32; 2];
            set_mask_bits(&mut out_[bid], reg_info.rglob);
            in_[bid].copy_from(&out_[bid]);
            in_[bid].iter_ones().for_each(|t| {
                nlv[kbase(fn_.tmps[TmpId::from_index(t)].cls)] += 1;
            });

            if blk.jmp.arg.as_call().is_some() {
                debug_assert_eq!(in_[bid].count_ones(), u32::from(reg_info.nrglob));
                debug_assert_eq!(low64_mask(&in_[bid]), reg_info.rglob);
                let (rmask, rcnt) = target.ret_regs(blk.jmp.arg);
                // Return blocks overwrite `nlv` with return register counts (`live.c:75-78`).
                nlv = [i32::from(rcnt[0]), i32::from(rcnt[1])];
                set_mask_bits(&mut in_[bid], rmask);
            } else {
                bset(
                    blk.jmp.arg,
                    &mut in_[bid],
                    &mut gen_[bid],
                    &mut nlv,
                    &fn_.tmps,
                );
            }
            nlive[bid] = nlv;

            blk.ins.iter().rev().for_each(|ins| {
                if ins.op == Op::Call && ins.arg[1].as_call().is_some() {
                    let (rmask, m_ret) = target.ret_regs(ins.arg[1]);
                    clear_mask_bits(&mut in_[bid], rmask);
                    [0usize, 1usize].into_iter().for_each(|k| {
                        nlv[k] -= i32::from(m_ret[k]);
                        nlv[k] += i32::from(reg_info.nrsave[k]);
                        if nlv[k] > nlive[bid][k] {
                            nlive[bid][k] = nlv[k];
                        }
                    });
                    let (amask, m_arg) = target.arg_regs(ins.arg[1]);
                    set_mask_bits(&mut in_[bid], amask);
                    [0usize, 1usize].into_iter().for_each(|k| {
                        nlv[k] -= i32::from(reg_info.nrsave[k]);
                        nlv[k] += i32::from(m_arg[k]);
                    });
                }

                if ins.to != Ref::None {
                    debug_assert!(ins.to.as_tmp().is_some());
                    if let Some(t) = ins.to.as_tmp() {
                        if in_[bid].contains(t.index()) {
                            nlv[kbase(fn_.tmps[t].cls)] -= 1;
                        }
                        gen_[bid].set(t.index());
                        in_[bid].clear(t.index());
                    }
                }

                ins.arg.into_iter().for_each(|arg| match arg {
                    Ref::Mem(mid) => {
                        let ma = fn_.mems[mid];
                        bset(ma.base, &mut in_[bid], &mut gen_[bid], &mut nlv, &fn_.tmps);
                        bset(ma.index, &mut in_[bid], &mut gen_[bid], &mut nlv, &fn_.tmps);
                    }
                    other => bset(other, &mut in_[bid], &mut gen_[bid], &mut nlv, &fn_.tmps),
                });

                [0usize, 1usize].into_iter().for_each(|k| {
                    if nlv[k] > nlive[bid][k] {
                        nlive[bid][k] = nlv[k];
                    }
                });
            });
        });
    }

    if let Some(ctx) = dbg
        && ctx.is_enabled(DebugFlags::L)
    {
        let _ = writeln!(ctx.out, "\n> Liveness analysis:");
        fn_.rpo.iter().copied().for_each(|bid| {
            let blk = &fn_.blks[bid];
            let _ = write!(ctx.out, "\t{:<10}in:   ", blk.name);
            let _ = dumpts(&in_[bid], &fn_.tmps, ctx.out);
            let _ = write!(ctx.out, "\t          out:  ");
            let _ = dumpts(&out_[bid], &fn_.tmps, ctx.out);
            let _ = write!(ctx.out, "\t          gen:  ");
            let _ = dumpts(&gen_[bid], &fn_.tmps, ctx.out);
            let _ = writeln!(
                ctx.out,
                "\t          live: {} {}",
                nlive[bid][0], nlive[bid][1]
            );
        });
    }

    LiveInfo {
        in_,
        out_,
        gen_,
        nlive,
    }
}

/// Computes backward liveness sets and per-block peak register pressure (`live.c:filllive`).
pub fn filllive<T: TargetSpec>(
    fn_: &Fn,
    cfg: &CfgInfo,
    target: &T,
    dbg: Option<&mut DebugCtx<'_>>,
) -> LiveInfo {
    filllive_internal(fn_, cfg, target, dbg)
}
