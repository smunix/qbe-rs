//! Dead-store elimination and non-escaping stack-slot fusion (`mem.c:coalesce`).

use qbe_ir::{
    AliasInfo, AliasKind, BlkId, CfgInfo, DebugCtx, DebugFlags, Fn, Idx, Ins, Jmp, JmpKind, Op,
    Ref, SecondaryMap, TMP0, TmpId, UseInfo, UseSite, print_fn,
};

use crate::alias::get_alias;
use crate::cfg::loopiter;

/// Half-open live interval `[a, b)` with `0 <= a`; `b == 0` denotes an empty interval.
#[derive(Copy, Clone, Eq, PartialEq, Debug, Default)]
struct Range {
    a: i32,
    b: i32,
}

impl Range {
    #[inline]
    const fn contains(self, n: i32) -> bool {
        self.a <= n && n < self.b
    }

    #[inline]
    const fn overlaps(self, other: Self) -> bool {
        self.b != 0 && other.b != 0 && self.a < other.b && other.a < self.b
    }

    #[inline]
    fn add(&mut self, n: i32) {
        if self.b == 0 {
            self.a = n;
            self.b = n + 1;
        } else if n < self.a {
            self.a = n;
        } else if n >= self.b {
            self.b = n + 1;
        }
    }
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
struct StoreSite {
    ip: i32,
    pos: (BlkId, usize),
}

struct Slot {
    tmp: TmpId,
    size: i32,
    written_mask: u64,
    live_mask: u64,
    range: Range,
    rep: Option<usize>,
    stores: Vec<StoreSite>,
    def_pos: (BlkId, usize),
}

#[inline]
const fn shift_byte_mask(x: u64, off: i64) -> u64 {
    if off <= -64 || off >= 64 {
        0
    } else if off < 0 {
        x >> ((-off) as u32)
    } else {
        x << (off as u32)
    }
}

fn lookup_slot(
    r: Ref,
    fn_: &Fn,
    alias_info: &AliasInfo,
    tmp_to_slot: &SecondaryMap<TmpId, Option<usize>>,
) -> Option<(usize, i64)> {
    let a = get_alias(r, fn_, alias_info);
    if a.kind != AliasKind::Loc {
        return None;
    }
    let base = a.base?;
    let slot_idx = (*tmp_to_slot.get(base)?)?;
    Some((slot_idx, a.offset))
}

fn record_load(
    r: Ref,
    x: u64,
    ip: i32,
    fn_: &Fn,
    alias_info: &AliasInfo,
    tmp_to_slot: &SecondaryMap<TmpId, Option<usize>>,
    slots: &mut [Slot],
) {
    if let Some((slot_idx, off)) = lookup_slot(r, fn_, alias_info, tmp_to_slot) {
        let s = &mut slots[slot_idx];
        s.live_mask |= shift_byte_mask(x, off);
        s.live_mask &= s.written_mask;
        if s.live_mask != 0 {
            s.range.add(ip);
        }
    }
}

fn record_store(
    r: Ref,
    x: u64,
    site: StoreSite,
    fn_: &Fn,
    alias_info: &AliasInfo,
    tmp_to_slot: &SecondaryMap<TmpId, Option<usize>>,
    slots: &mut [Slot],
) {
    if let Some((slot_idx, off)) = lookup_slot(r, fn_, alias_info, tmp_to_slot) {
        let s = &mut slots[slot_idx];
        if s.live_mask != 0 {
            s.range.add(site.ip);
            s.live_mask &= !shift_byte_mask(x, off);
        } else {
            s.stores.push(site);
        }
    }
}

fn kill_slot_tmp(tid: TmpId, fn_: &mut Fn, uses: &UseInfo) {
    let Some(tu) = uses.tmps.get(tid) else {
        return;
    };
    debug_assert!(tu.ndef == 1 && tu.def.is_some());
    let Some((def_bid, def_idx)) = tu.def else {
        return;
    };
    let def_ins = &mut fn_.blks[def_bid].ins[def_idx.as_usize()];
    if def_ins.op == Op::Nop {
        return;
    }
    if def_ins.op.is_load() {
        def_ins.op = Op::Copy;
        def_ins.arg[0] = Ref::UNDEF;
        return;
    }
    *def_ins = Ins::nop();
    tu.uses.iter().copied().for_each(|site| match site {
        UseSite::Jmp(ubid) => {
            debug_assert!(fn_.blks[ubid].jmp.kind.is_ret());
            fn_.blks[ubid].jmp = Jmp::new(JmpKind::Ret0, Ref::None);
        }
        UseSite::Ins(ubid, uidx) => {
            let uins = fn_.blks[ubid].ins[uidx.as_usize()];
            if let Some(to_tid) = uins.to.as_tmp() {
                kill_slot_tmp(to_tid, fn_, uses);
            } else if uins.op.is_arg() {
                debug_assert_eq!(uins.op, Op::Argc);
                fn_.blks[ubid].ins[uidx.as_usize()].arg[1] = Ref::CON_Z;
            } else {
                if uins.op == Op::Blit0 {
                    fn_.blks[ubid].ins[uidx.as_usize() + 1] = Ins::nop();
                }
                fn_.blks[ubid].ins[uidx.as_usize()] = Ins::nop();
            }
        }
        UseSite::Phi(_, _) => {
            debug_assert!(false, "non-escaping Loc slot cannot be used in a Phi");
        }
    });
}

/// Eliminates dead stores and fuses non-overlapping non-escaping stack slots (`mem.c:coalesce`).
pub fn coalesce(
    fn_: &mut Fn,
    cfg: &CfgInfo,
    uses: &UseInfo,
    alias_info: &AliasInfo,
    mut dbg: Option<&mut DebugCtx<'_>>,
) {
    if fn_.rpo.is_empty() {
        return;
    }

    let ntmps = fn_.tmps.len();
    let mut tmp_to_slot: SecondaryMap<TmpId, Option<usize>> = SecondaryMap::with_len(ntmps, None);
    let mut slots: Vec<Slot> = Vec::new();

    ((TMP0 as usize)..ntmps).for_each(|t_idx| {
        let tid = TmpId::from_index(t_idx);
        let Some(&a) = alias_info.aliases.get(tid) else {
            return;
        };
        if a.kind == AliasKind::Loc
            && a.slot == Some(tid)
            && a.loc_size != -1
            && let Some(tu) = uses.tmps.get(tid)
            && tu.def_blk == Some(fn_.start)
            && let Some((def_bid, def_idx)) = tu.def
        {
            let slot_idx = slots.len();
            tmp_to_slot[tid] = Some(slot_idx);
            slots.push(Slot {
                tmp: tid,
                size: a.loc_size,
                written_mask: a.loc_mask,
                live_mask: 0,
                range: Range::default(),
                rep: None,
                stores: Vec::new(),
                def_pos: (def_bid, def_idx.as_usize()),
            });
        }
    });

    // Pass-local scratch table replacing C QBE's overloaded `Blk.loop` field (`mem.c:245-247`).
    let mut max_loop_rpo: SecondaryMap<BlkId, i32> = SecondaryMap::with_len(fn_.blks.len(), -1);
    loopiter(fn_, cfg, |hd, b| {
        if let Some(b_rpo) = fn_.blks[b].rpo_id {
            let b_rpo_i32 = b_rpo as i32;
            if max_loop_rpo[hd] < b_rpo_i32 {
                max_loop_rpo[hd] = b_rpo_i32;
            }
        }
    });

    let nblk = fn_.rpo.len();
    let mut blits: Vec<(BlkId, usize)> = Vec::new();
    let mut br: Vec<Range> = vec![Range::default(); nblk];
    let mut ip: i32 = i32::MAX - 1;

    (0..nblk).rev().for_each(|n| {
        let bid = fn_.rpo[n];
        let blk = &fn_.blks[bid];
        let succs = [blk.s1, blk.s2];
        br[n].b = ip;
        ip -= 1;

        slots.iter_mut().for_each(|s| {
            s.live_mask = 0;
            succs.into_iter().flatten().for_each(|sb| {
                if let Some(m_u32) = fn_.blks[sb].rpo_id {
                    let m = m_u32 as usize;
                    if m > n && s.range.contains(br[m].a) {
                        s.live_mask = s.written_mask;
                        s.range.add(ip);
                    }
                }
            });
        });

        if blk.jmp.kind == JmpKind::Retc {
            ip -= 1;
            record_load(
                blk.jmp.arg,
                u64::MAX,
                ip,
                fn_,
                alias_info,
                &tmp_to_slot,
                &mut slots,
            );
        }

        (0..blk.ins.len()).rev().for_each(|ins_idx| {
            let ins = blk.ins[ins_idx];
            if ins.op == Op::Argc {
                ip -= 1;
                record_load(
                    ins.arg[1],
                    u64::MAX,
                    ip,
                    fn_,
                    alias_info,
                    &tmp_to_slot,
                    &mut slots,
                );
            }
            if let Some(lsz) = ins.load_size() {
                let x = (1u64 << lsz) - 1;
                ip -= 1;
                record_load(ins.arg[0], x, ip, fn_, alias_info, &tmp_to_slot, &mut slots);
            }
            if let Some(ssz) = ins.store_size() {
                let x = (1u64 << ssz) - 1;
                let cur_ip = ip;
                ip -= 1;
                record_store(
                    ins.arg[1],
                    x,
                    StoreSite {
                        ip: cur_ip,
                        pos: (bid, ins_idx),
                    },
                    fn_,
                    alias_info,
                    &tmp_to_slot,
                    &mut slots,
                );
            }
            if ins.op == Op::Blit0 {
                let blit1 = blk.ins[ins_idx + 1];
                debug_assert_eq!(blit1.op, Op::Blit1);
                let sz = blit1.arg[0]
                    .as_int()
                    .expect("Blit1 arg[0] must be Ref::Int")
                    .unsigned_abs() as usize;
                let x = if sz >= 64 { u64::MAX } else { (1u64 << sz) - 1 };
                let cur_ip = ip;
                ip -= 1;
                record_store(
                    ins.arg[1],
                    x,
                    StoreSite {
                        ip: cur_ip,
                        pos: (bid, ins_idx),
                    },
                    fn_,
                    alias_info,
                    &tmp_to_slot,
                    &mut slots,
                );
                record_load(ins.arg[0], x, ip, fn_, alias_info, &tmp_to_slot, &mut slots);
                blits.push((bid, ins_idx));
            }
        });

        let loop_end = max_loop_rpo[bid];
        slots.iter_mut().for_each(|s| {
            if s.live_mask != 0 {
                s.range.add(ip);
                if loop_end != -1 {
                    debug_assert!(loop_end >= n as i32);
                    s.range.add(br[loop_end as usize].b - 1);
                }
            }
        });
        br[n].a = ip;
    });

    slots.iter().for_each(|s| {
        s.stores.iter().copied().for_each(|st| {
            if !s.range.contains(st.ip) {
                let (bid, idx) = st.pos;
                if fn_.blks[bid].ins[idx].op == Op::Blit0 {
                    fn_.blks[bid].ins[idx + 1] = Ins::nop();
                }
                fn_.blks[bid].ins[idx] = Ins::nop();
            }
        });
    });

    let mut total: u32 = 0;
    let mut freed: u32 = 0;
    let mut killed_tmps: Vec<TmpId> = Vec::new();
    let mut live_slots: Vec<Slot> = Vec::with_capacity(slots.len());
    slots.into_iter().for_each(|s| {
        total += s.size as u32;
        if s.range.b == 0 {
            killed_tmps.push(s.tmp);
            freed += s.size as u32;
        } else {
            live_slots.push(s);
        }
    });

    if let Some(ctx) = dbg.as_deref_mut()
        && ctx.is_enabled(DebugFlags::M)
    {
        let _ = writeln!(ctx.out, "\n> Slot coalescing:");
        if !killed_tmps.is_empty() {
            let _ = write!(ctx.out, "\tkill [");
            killed_tmps.iter().copied().for_each(|tid| {
                let _ = write!(ctx.out, " %{}", fn_.tmps[tid].name);
            });
            let _ = writeln!(ctx.out, " ]");
        }
    }

    killed_tmps
        .into_iter()
        .rev()
        .for_each(|tid| kill_slot_tmp(tid, fn_, uses));

    live_slots.sort_by(|a, b| b.size.cmp(&a.size).then_with(|| a.range.a.cmp(&b.range.a)));
    let nsl = live_slots.len();
    let mut fused: u32 = 0;

    (0..nsl).for_each(|n| {
        if live_slots[n].rep.is_some() {
            return;
        }
        live_slots[n].rep = Some(n);
        let mut union_range = live_slots[n].range;
        ((n + 1)..nsl).for_each(|j| {
            if live_slots[j].rep.is_some() || live_slots[j].range.b == 0 {
                return;
            }
            let sj_range = live_slots[j].range;
            let interferes = union_range.overlaps(sj_range)
                && (n..j).any(|m| {
                    live_slots[m].rep == Some(n) && live_slots[m].range.overlaps(sj_range)
                });
            if !interferes {
                union_range.add(sj_range.a);
                union_range.add(sj_range.b - 1);
                live_slots[j].rep = Some(n);
                fused += live_slots[j].size as u32;
            }
        });
    });

    tmp_to_slot.values_mut().for_each(|entry| *entry = None);
    (0..nsl).for_each(|idx| {
        let t_tid = live_slots[idx].tmp;
        tmp_to_slot[t_tid] = Some(idx);
        let rep_idx = live_slots[idx]
            .rep
            .expect("every live slot must have a representative");
        if rep_idx == idx {
            return;
        }
        let (t_bid, t_ins_idx) = live_slots[idx].def_pos;
        let (rep_bid, rep_ins_idx) = live_slots[rep_idx].def_pos;
        debug_assert_eq!(t_bid, rep_bid);
        let t_op = fn_.blks[t_bid].ins[t_ins_idx].op;
        let rep_ins = &mut fn_.blks[rep_bid].ins[rep_ins_idx];
        if t_op > rep_ins.op {
            rep_ins.op = t_op;
        }
        fn_.blks[t_bid].ins[t_ins_idx] = Ins::nop();
        if t_ins_idx < rep_ins_idx {
            // Move the representative alloc earlier so it dominates every newly substituted use.
            fn_.blks[t_bid].ins[t_ins_idx] = fn_.blks[rep_bid].ins[rep_ins_idx];
            fn_.blks[rep_bid].ins[rep_ins_idx] = Ins::nop();
            live_slots[rep_idx].def_pos = (t_bid, t_ins_idx);
        }
        let rep_ref = Ref::Tmp(live_slots[rep_idx].tmp);
        let old_ref = Ref::Tmp(t_tid);
        if let Some(tu) = uses.tmps.get(t_tid) {
            tu.uses.iter().copied().for_each(|site| match site {
                UseSite::Jmp(ubid) => {
                    fn_.blks[ubid].jmp.arg = rep_ref;
                }
                UseSite::Ins(ubid, uidx) => {
                    let uins = &mut fn_.blks[ubid].ins[uidx.as_usize()];
                    if uins.arg[0] == old_ref {
                        uins.arg[0] = rep_ref;
                    }
                    if uins.arg[1] == old_ref {
                        uins.arg[1] = rep_ref;
                    }
                }
                UseSite::Phi(_, _) => {
                    debug_assert!(false, "non-escaping Loc slot cannot be used in a Phi");
                }
            });
        }
    });

    blits.into_iter().for_each(|(bid, idx)| {
        let ins = fn_.blks[bid].ins[idx];
        if ins.op != Op::Blit0 {
            return;
        }
        if let Some((s_idx, off0)) = lookup_slot(ins.arg[0], fn_, alias_info, &tmp_to_slot)
            && let Some((s0_idx, off1)) = lookup_slot(ins.arg[1], fn_, alias_info, &tmp_to_slot)
            && live_slots[s_idx].rep == live_slots[s0_idx].rep
        {
            if off0 < off1 {
                let sz = fn_.blks[bid].ins[idx + 1].arg[0]
                    .as_int()
                    .expect("Blit1 arg[0] must be Ref::Int");
                debug_assert!(sz >= 0);
                fn_.blks[bid].ins[idx + 1].arg[0] = Ref::Int(-sz);
            } else if off0 == off1 {
                fn_.blks[bid].ins[idx] = Ins::nop();
                fn_.blks[bid].ins[idx + 1] = Ins::nop();
            }
        }
    });

    if let Some(ctx) = dbg
        && ctx.is_enabled(DebugFlags::M)
    {
        (0..nsl).for_each(|i0| {
            if live_slots[i0].rep != Some(i0) {
                return;
            }
            let _ = write!(ctx.out, "\tfuse ({:3}b) [", live_slots[i0].size);
            (i0..nsl)
                .filter(|&j| live_slots[j].rep == Some(i0))
                .for_each(|j| {
                    let s = &live_slots[j];
                    let _ = write!(ctx.out, " %{}", fn_.tmps[s.tmp].name);
                    if s.range.b != 0 {
                        let _ = write!(ctx.out, "[{},{})", s.range.a - ip, s.range.b - ip);
                    } else {
                        let _ = write!(ctx.out, "{{}}");
                    }
                });
            let _ = writeln!(ctx.out, " ]");
        });
        let _ = writeln!(
            ctx.out,
            "\tsums {freed}/{fused}/{total} (killed/fused/total)\n"
        );
        let _ = print_fn(fn_, ctx.interner, ctx.out);
    }
}
