//! Post-ABI instruction simplification: `Oblit0`/`Oblit1` expansion and power-of-two `udiv`/`urem` lowering (`simpl.c`).

use qbe_ir::{BlkId, Cls, Con, Fn, Ins, InsBuf, Op, Ref, SecondaryMap, ValCls};

fn blit(sd: [Ref; 2], raw_sz: i32, buf: &mut InsBuf, fn_: &mut Fn) {
    const TBL: [(Op, Op, ValCls, i32); 4] = [
        (Op::Storel, Op::Load, ValCls::Kl, 8),
        (Op::Storew, Op::Load, ValCls::Kw, 4),
        (Op::Storeh, Op::Loaduh, ValCls::Kw, 2),
        (Op::Storeb, Op::Loadub, ValCls::Kw, 1),
    ];

    let fwd = raw_sz >= 0;
    let sz = raw_sz.unsigned_abs() as i32;
    let off = if fwd { sz } else { 0 };

    let _ = TBL
        .iter()
        .fold((sz, off), |(mut rem, mut cur_off), &(st, ld, cls, n)| {
            let count = (rem / n) as usize;
            (0..count).for_each(|_| {
                if fwd {
                    cur_off -= n;
                }
                let r = Ref::Tmp(fn_.new_tmp(Some("blt"), Cls::Kl));
                let r_dst = Ref::Tmp(fn_.new_tmp(Some("blt"), Cls::Kl));
                let ro = Ref::Con(fn_.get_con(i64::from(cur_off)));
                // Store opcodes use `ValCls::Kw` (slot 0 in `OP_TABLE`) for operand class lookup.
                buf.emit(Ins::new(st, ValCls::Kw, Ref::None, r, r_dst));
                buf.emit(Ins::new(Op::Add, ValCls::Kl, r_dst, sd[1], ro));
                let r_src = Ref::Tmp(fn_.new_tmp(Some("blt"), Cls::Kl));
                buf.emit(Ins::new(ld, cls, r, r_src, Ref::None));
                buf.emit(Ins::new(Op::Add, ValCls::Kl, r_src, sd[0], ro));
                if !fwd {
                    cur_off += n;
                }
                rem -= n;
            });
            (rem, cur_off)
        });
}

fn collect_reachable_rpo(
    bid: BlkId,
    fn_: &Fn,
    visited: &mut SecondaryMap<BlkId, bool>,
    postorder: &mut Vec<BlkId>,
) {
    if visited[bid] {
        return;
    }
    visited[bid] = true;
    let blk = &fn_.blks[bid];
    if let Some(s1) = blk.s1 {
        collect_reachable_rpo(s1, fn_, visited, postorder);
    }
    if let Some(s2) = blk.s2 {
        collect_reachable_rpo(s2, fn_, visited, postorder);
    }
    postorder.push(bid);
}

fn active_blocks(fn_: &Fn) -> Vec<BlkId> {
    if fn_.blks.is_empty() {
        return Vec::new();
    }
    let rpo_covers_all_succs = !fn_.rpo.is_empty()
        && fn_.rpo.iter().copied().all(|bid| {
            let blk = &fn_.blks[bid];
            blk.s1.is_none_or(|s| fn_.blks[s].rpo_id.is_some())
                && blk.s2.is_none_or(|s| fn_.blks[s].rpo_id.is_some())
        });
    if rpo_covers_all_succs {
        return fn_.rpo.clone();
    }
    // `abi1` may split blocks before the next `fillcfg`, so fall back to reachability from `start`.
    let mut visited = SecondaryMap::with_len(fn_.blks.len(), false);
    let mut postorder = Vec::with_capacity(fn_.blks.len());
    collect_reachable_rpo(fn_.start, fn_, &mut visited, &mut postorder);
    postorder.reverse();
    postorder
}

fn simpl_blk(fn_: &mut Fn, bid: BlkId) {
    let old_ins = std::mem::take(&mut fn_.blks[bid].ins);
    let mut buf = InsBuf::with_capacity(old_ins.len());
    let mut idx = old_ins.len();

    std::iter::from_fn(|| {
        if idx == 0 {
            return None;
        }
        idx -= 1;
        let mut ins = old_ins[idx];
        match ins.op {
            Op::Blit1 => {
                debug_assert!(idx > 0 && old_ins[idx - 1].op == Op::Blit0);
                let blit0 = old_ins[idx - 1];
                idx -= 1;
                let sz = ins.arg[0].as_int().expect("Blit1 arg[0] must be Ref::Int");
                blit(blit0.arg, sz, &mut buf, fn_);
            }
            Op::Udiv | Op::Urem => {
                if ins.cls.kbase() == 0
                    && let Some(cid) = ins.arg[1].as_con()
                    && let Con::Bits { bits, .. } = fn_.cons[cid]
                {
                    let eff_bits = if ins.cls == ValCls::Kw {
                        bits & 0xffff_ffff
                    } else {
                        bits
                    };
                    if eff_bits.is_power_of_two() {
                        let n = eff_bits.trailing_zeros();
                        if ins.op == Op::Urem {
                            ins.op = Op::And;
                            ins.arg[1] = Ref::Con(fn_.get_con(((1u64 << n) - 1) as i64));
                        } else {
                            ins.op = Op::Shr;
                            ins.arg[1] = Ref::Con(fn_.get_con(i64::from(n)));
                        }
                    }
                }
                buf.emit(ins);
            }
            _ => buf.emit(ins),
        }
        Some(())
    })
    .for_each(|()| {});

    fn_.blks[bid].ins = buf.finish();
}

/// Lowers `Oblit0`/`Oblit1` pairs and power-of-two unsigned division/remainder (`simpl.c:simpl`).
pub fn simpl(fn_: &mut Fn) {
    active_blocks(fn_)
        .into_iter()
        .for_each(|bid| simpl_blk(fn_, bid));
}
