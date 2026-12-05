//! Redundant load elimination and partial-byte store-to-load forwarding (`load.c`).

use itertools::Itertools;
use qbe_ir::{
    AliasInfo, AliasKind, BlkId, CfgInfo, Con, DebugCtx, DebugFlags, DomInfo, Fn, Ins, Op, Phi,
    Ref, ValCls, print_fn,
};

use crate::alias::{AliasResult, aliases, escapes};
use crate::cfg::dom;

#[inline]
const fn byte_mask(width: i32) -> u64 {
    if width <= 0 {
        0
    } else if width >= 8 {
        u64::MAX
    } else {
        (1u64 << (8 * width)) - 1
    }
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum LocKind {
    Root,
    Load,
    NoLoad,
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
struct Loc {
    kind: LocKind,
    off: usize,
    blk: BlkId,
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
struct Slice {
    r: Ref,
    off: i32,
    sz: i32,
    cls: ValCls,
}

enum InsertPayload {
    Ins(Ins),
    Phi { sl: Slice, phi: Phi },
}

struct LoadInsert {
    num: u32,
    rpo_bid: u32,
    off: usize,
    payload: InsertPayload,
}

struct LoadCtx<'a> {
    fn_: &'a mut Fn,
    cfg: &'a CfgInfo,
    dom_info: &'a DomInfo,
    alias_info: &'a AliasInfo,
    inum: u32,
    log: Vec<LoadInsert>,
}

fn rebase(sl: &mut Slice, alias_info: &AliasInfo) {
    let Some(tid) = sl.r.as_tmp() else {
        return;
    };
    let a = alias_info.aliases[tid];
    if i16::try_from(a.offset).is_ok()
        && matches!(a.kind, AliasKind::Loc | AliasKind::Esc | AliasKind::Unk)
        && let Some(base) = a.base
    {
        sl.r = Ref::Tmp(base);
        sl.off = a.offset as i32;
    }
}

fn killsl(r: Ref, sl: Slice, alias_info: &AliasInfo) -> bool {
    let Some(tid) = sl.r.as_tmp() else {
        return false;
    };
    let a = alias_info.aliases[tid];
    match a.kind {
        AliasKind::Loc | AliasKind::Esc | AliasKind::Unk => a.base.map(Ref::Tmp) == Some(r),
        AliasKind::Con | AliasKind::Sym => false,
        AliasKind::Bot => unreachable!("unexpected AliasKind::Bot in loadopt::killsl"),
    }
}

impl<'a> LoadCtx<'a> {
    fn iins(&mut self, cls: ValCls, op: Op, a0: Ref, a1: Ref, loc: Loc) -> Ref {
        let to = Ref::Tmp(self.fn_.new_tmp(Some("ld"), cls.as_cls()));
        let rpo_bid = self.fn_.blks[loc.blk]
            .rpo_id
            .expect("reachable block must have rpo_id");
        let num = self.inum;
        self.inum = self.inum.wrapping_add(1);
        self.log.push(LoadInsert {
            num,
            rpo_bid,
            off: loc.off,
            payload: InsertPayload::Ins(Ins::new(op, cls, to, a0, a1)),
        });
        to
    }

    fn cast(&mut self, r: &mut Ref, cls: ValCls, loc: Loc) {
        if r.as_con().is_some() {
            return;
        }
        let tid = r.as_tmp().expect("cast expects Ref::Tmp or Ref::Con");
        let cls0 = ValCls::try_from(self.fn_.tmps[tid].cls)
            .expect("temporary in loadopt must have a concrete ValCls");
        if cls0 == cls || (cls == ValCls::Kw && cls0 == ValCls::Kl) {
            return;
        }
        if !cls0.is_wide() && cls.is_wide() {
            if cls0 == ValCls::Ks {
                *r = self.iins(ValCls::Kw, Op::Cast, *r, Ref::None, loc);
            }
            *r = self.iins(ValCls::Kl, Op::Extuw, *r, Ref::None, loc);
            if cls == ValCls::Kd {
                *r = self.iins(ValCls::Kd, Op::Cast, *r, Ref::None, loc);
            }
        } else {
            if cls0 == ValCls::Kd && cls != ValCls::Kl {
                *r = self.iins(ValCls::Kl, Op::Cast, *r, Ref::None, loc);
            }
            if cls0 != ValCls::Kd || cls != ValCls::Kw {
                *r = self.iins(cls, Op::Cast, *r, Ref::None, loc);
            }
        }
    }

    fn mask(&mut self, cls: ValCls, r: &mut Ref, msk: u64, loc: Loc) {
        self.cast(r, cls, loc);
        let mask_con = Ref::Con(self.fn_.get_con(msk as i64));
        *r = self.iins(cls, Op::And, *r, mask_con, loc);
    }

    fn emit_load(&mut self, sl: Slice, msk: u64, loc: Loc) -> Ref {
        let ld = match sl.sz {
            1 => Op::Loadub,
            2 => Op::Loaduh,
            4 => Op::Loaduw,
            8 => Op::Load,
            other => unreachable!("unsupported load slice size {other}"),
        };
        let all = msk == byte_mask(sl.sz);
        let cls = if all {
            sl.cls
        } else if sl.sz > 4 {
            ValCls::Kl
        } else {
            ValCls::Kw
        };
        let mut r = sl.r;
        if let Some(tid) = r.as_tmp() {
            let a = self.alias_info.aliases[tid];
            let off = a.offset.wrapping_add(i64::from(sl.off));
            match a.kind {
                AliasKind::Loc | AliasKind::Esc | AliasKind::Unk => {
                    let base = a.base.expect("stack/unknown alias must have a base");
                    r = Ref::Tmp(base);
                    if off != 0 {
                        let off_con = Ref::Con(self.fn_.get_con(off));
                        r = self.iins(ValCls::Kl, Op::Add, r, off_con, loc);
                    }
                }
                AliasKind::Sym => {
                    let sym = a.sym.expect("symbol alias must have a Sym");
                    r = Ref::Con(self.fn_.new_con(Con::addr(sym, off)));
                }
                AliasKind::Con => {
                    r = Ref::Con(self.fn_.get_con(off));
                }
                AliasKind::Bot => unreachable!("unexpected AliasKind::Bot in loadopt::emit_load"),
            }
        } else if sl.off != 0
            && let Some(cid) = r.as_con()
        {
            r = match self.fn_.cons[cid] {
                Con::Addr { sym, offset } => Ref::Con(
                    self.fn_
                        .new_con(Con::addr(sym, offset.wrapping_add(i64::from(sl.off)))),
                ),
                Con::Bits { bits, .. } => Ref::Con(
                    self.fn_
                        .get_con((bits as i64).wrapping_add(i64::from(sl.off))),
                ),
                Con::Undef => r,
            };
        }
        r = self.iins(cls, ld, r, Ref::None, loc);
        if !all {
            self.mask(cls, &mut r, msk, loc);
        }
        r
    }

    fn rollback_or_load(
        &mut self,
        sl: Slice,
        msk: u64,
        il: Loc,
        saved_log: usize,
        saved_ntmp: usize,
    ) -> Ref {
        self.fn_.tmps.truncate(saved_ntmp);
        self.log.truncate(saved_log);
        if il.kind != LocKind::Load {
            return Ref::None;
        }
        self.emit_load(sl, msk, il)
    }

    fn def(&mut self, sl: Slice, msk: u64, b: BlkId, start_ins: Option<usize>, il: Loc) -> Ref {
        debug_assert!(dom(b, il.blk, self.fn_, self.dom_info));
        let saved_log = self.log.len();
        let saved_ntmp = self.fn_.tmps.len();

        let mut idx = start_ins.unwrap_or_else(|| self.fn_.blks[b].ins.len());
        let cls = if sl.sz > 4 { ValCls::Kl } else { ValCls::Kw };
        let msks = byte_mask(sl.sz);

        // §6 Loop Justification #5: recursive backward CFG/instruction search with
        // Blit1->Blit0 pair skip, partial-byte mask composition, and transactional log.truncate() rollback.
        while idx > 0 {
            idx -= 1;
            let ins = self.fn_.blks[b].ins[idx];
            if killsl(ins.to, sl, self.alias_info)
                || (ins.op == Op::Call && escapes(sl.r, self.alias_info))
            {
                return self.rollback_or_load(sl, msk, il, saved_log, saved_ntmp);
            }

            let is_load = ins.op.is_load();
            let (mut sz, r1, mut r, blit_src) = if let Some(lsz) = ins.load_size() {
                (i32::from(lsz), ins.arg[0], ins.to, None)
            } else if let Some(ssz) = ins.store_size() {
                (i32::from(ssz), ins.arg[1], ins.arg[0], None)
            } else if ins.op == Op::Blit1 {
                let bsz = ins.arg[0]
                    .as_int()
                    .expect("Blit1 arg[0] must be Ref::Int")
                    .unsigned_abs() as i32;
                debug_assert!(idx > 0);
                idx -= 1;
                let blit0 = self.fn_.blks[b].ins[idx];
                debug_assert_eq!(blit0.op, Op::Blit0);
                (bsz, blit0.arg[1], Ref::None, Some(blit0.arg[0]))
            } else {
                continue;
            };

            let (ares, mut off) = aliases(sl.r, sl.off, sl.sz, r1, sz, self.fn_, self.alias_info);
            match ares {
                AliasResult::MustAlias => {
                    let mut sl1 = sl;
                    if let Some(src_ref) = blit_src {
                        sl1.r = src_ref;
                        if off >= 0 {
                            debug_assert!(off < sz);
                            sl1.off = off;
                            sz -= off;
                            off = 0;
                        } else {
                            sl1.off = 0;
                            sl1.sz += off;
                        }
                        if sz > sl1.sz {
                            sz = sl1.sz;
                        }
                        debug_assert!(sz <= 8);
                        sl1.sz = sz;
                    }

                    let (msk1, op, shift_bytes) = if off < 0 {
                        let pos_off = -off;
                        let shift_bits = 8 * pos_off;
                        let m = if shift_bits >= 64 {
                            0
                        } else {
                            (byte_mask(sz) << shift_bits) & msks
                        };
                        (m, Op::Shl, pos_off)
                    } else {
                        let shift_bits = 8 * off;
                        let m = if shift_bits >= 64 {
                            0
                        } else {
                            (byte_mask(sz) >> shift_bits) & msks
                        };
                        (m, Op::Shr, off)
                    };

                    if (msk1 & msk) == 0 {
                        continue;
                    }

                    if blit_src.is_some() {
                        r = self.def(sl1, byte_mask(sz), b, Some(idx), il);
                        if r.is_none() {
                            return self.rollback_or_load(sl, msk, il, saved_log, saved_ntmp);
                        }
                    }

                    if shift_bytes != 0 {
                        let cls1 = if op == Op::Shr && shift_bytes + sl.sz > 4 {
                            ValCls::Kl
                        } else {
                            cls
                        };
                        self.cast(&mut r, cls1, il);
                        let sh_con = Ref::Con(self.fn_.get_con(i64::from(8 * shift_bytes)));
                        r = self.iins(cls1, op, r, sh_con, il);
                    }

                    if (msk1 & msk) != msk1 || shift_bytes + sz < sl.sz {
                        self.mask(cls, &mut r, msk1 & msk, il);
                    }

                    if (msk & !msk1) != 0 {
                        let r1 = self.def(sl, msk & !msk1, b, Some(idx), il);
                        if r1.is_none() {
                            return self.rollback_or_load(sl, msk, il, saved_log, saved_ntmp);
                        }
                        r = self.iins(cls, Op::Or, r, r1, il);
                    }

                    if msk == msks {
                        self.cast(&mut r, sl.cls, il);
                    }
                    return r;
                }
                AliasResult::MayAlias => {
                    if !is_load {
                        return self.rollback_or_load(sl, msk, il, saved_log, saved_ntmp);
                    }
                }
                AliasResult::NoAlias => {}
            }
        }

        let b_rpo = self.fn_.blks[b]
            .rpo_id
            .expect("reachable block must have rpo_id");
        if let Some(phi_to) = self.log.iter().find_map(|ist| match &ist.payload {
            InsertPayload::Phi { sl: psl, phi }
                if ist.rpo_bid == b_rpo
                    && psl.r == sl.r
                    && psl.off == sl.off
                    && psl.sz == sl.sz =>
            {
                Some(phi.to)
            }
            _ => None,
        }) {
            let mut r = phi_to;
            if msk != msks {
                self.mask(cls, &mut r, msk, il);
            } else {
                self.cast(&mut r, sl.cls, il);
            }
            return r;
        }

        if self.fn_.blks[b]
            .phis
            .iter()
            .filter(|phi| !phi.is_dead())
            .any(|phi| killsl(phi.to, sl, self.alias_info))
        {
            return self.rollback_or_load(sl, msk, il, saved_log, saved_ntmp);
        }

        let cfg = self.cfg;
        let preds = &cfg.preds[b];
        if preds.is_empty() {
            return self.rollback_or_load(sl, msk, il, saved_log, saved_ntmp);
        }
        if preds.len() == 1 {
            let bp = preds[0];
            let mut l = il;
            if self.fn_.blks[bp].s2.is_some() {
                l.kind = LocKind::NoLoad;
            }
            let r1 = self.def(sl, msk, bp, None, l);
            if r1.is_none() {
                return self.rollback_or_load(sl, msk, il, saved_log, saved_ntmp);
            }
            return r1;
        }

        let mut r = Ref::Tmp(self.fn_.new_tmp(Some("ld"), sl.cls.as_cls()));
        let phi_log_idx = self.log.len();
        self.log.push(LoadInsert {
            num: 0,
            rpo_bid: b_rpo,
            off: 0,
            payload: InsertPayload::Phi {
                sl,
                phi: Phi {
                    to: r,
                    cls: sl.cls,
                    args: Vec::with_capacity(preds.len()),
                },
            },
        });

        let all_ok = preds.iter().copied().try_for_each(|bp| {
            // Ledger #5: `loadopt` runs before `fillloop` (`loop = 0`), so `bp.loop < il.blk.loop`
            // is always false and `LocKind::NoLoad` preserves exact C QBE semantics.
            let l = Loc {
                kind: LocKind::NoLoad,
                off: self.fn_.blks[bp].ins.len(),
                blk: bp,
            };
            let r1 = self.def(sl, msks, bp, None, l);
            if r1.is_none() {
                return Err(());
            }
            if let InsertPayload::Phi { phi, .. } = &mut self.log[phi_log_idx].payload {
                phi.args.push((bp, r1));
            }
            Ok(())
        });

        if all_ok.is_err() {
            return self.rollback_or_load(sl, msk, il, saved_log, saved_ntmp);
        }

        if msk != msks {
            self.mask(cls, &mut r, msk, il);
        }
        r
    }
}

fn rewrite_forwarded_load(ins: &mut Ins) {
    let forwarded = ins.arg[1];
    ins.op = match ins.op {
        Op::Loadsb => Op::Extsb,
        Op::Loadub => Op::Extub,
        Op::Loadsh => Op::Extsh,
        Op::Loaduh => Op::Extuh,
        Op::Loadsw if ins.cls == ValCls::Kl => Op::Extsw,
        Op::Loaduw if ins.cls == ValCls::Kl => Op::Extuw,
        Op::Loadsw | Op::Loaduw | Op::Load => Op::Copy,
        other => other,
    };
    ins.arg[0] = forwarded;
    ins.arg[1] = Ref::None;
}

/// Eliminates redundant loads and forwards partial-byte stores using transactional rollback (`load.c:loadopt`).
pub fn loadopt(
    fn_: &mut Fn,
    cfg: &CfgInfo,
    dom_info: &DomInfo,
    alias_info: &AliasInfo,
    dbg: Option<&mut DebugCtx<'_>>,
) {
    let rpo_snap = fn_.rpo.clone();
    let mut log = {
        let mut ctx = LoadCtx {
            fn_,
            cfg,
            dom_info,
            alias_info,
            inum: 0,
            log: Vec::new(),
        };

        rpo_snap.iter().copied().for_each(|bid| {
            let nins = ctx.fn_.blks[bid].ins.len();
            (0..nins).for_each(|ins_idx| {
                let ins = ctx.fn_.blks[bid].ins[ins_idx];
                let Some(sz) = ins.load_size() else {
                    return;
                };
                let mut sl = Slice {
                    r: ins.arg[0],
                    off: 0,
                    sz: i32::from(sz),
                    cls: ins.cls,
                };
                let loc = Loc {
                    kind: LocKind::Root,
                    off: ins_idx,
                    blk: bid,
                };
                rebase(&mut sl, ctx.alias_info);
                let repl = ctx.def(sl, byte_mask(sl.sz), bid, Some(ins_idx), loc);
                ctx.fn_.blks[bid].ins[ins_idx].arg[1] = repl;
            });
        });

        ctx.log
    };

    log.sort_by_key(|ist| {
        let is_ins = !matches!(ist.payload, InsertPayload::Phi { .. });
        (
            ist.rpo_bid,
            is_ins,
            if is_ins { ist.off } else { 0 },
            if is_ins { ist.num } else { 0 },
        )
    });

    let mut log_iter = log.into_iter().peekable();
    rpo_snap.into_iter().enumerate().for_each(|(rpo_idx, bid)| {
        let rpo_u32 = rpo_idx as u32;
        log_iter
            .peeking_take_while(|ist| {
                ist.rpo_bid == rpo_u32 && matches!(ist.payload, InsertPayload::Phi { .. })
            })
            .for_each(|ist| {
                if let InsertPayload::Phi { phi, .. } = ist.payload {
                    fn_.blks[bid].phis.push(phi);
                }
            });

        let old_ins = std::mem::take(&mut fn_.blks[bid].ins);
        let mut new_ins = Vec::with_capacity(old_ins.len());
        old_ins
            .into_iter()
            .enumerate()
            .for_each(|(ins_idx, mut ins)| {
                new_ins.extend(
                    log_iter
                        .peeking_take_while(|ist| ist.rpo_bid == rpo_u32 && ist.off == ins_idx)
                        .filter_map(|ist| match ist.payload {
                            InsertPayload::Ins(i) => Some(i),
                            InsertPayload::Phi { .. } => None,
                        }),
                );
                if ins.op.is_load() && !ins.arg[1].is_none() {
                    rewrite_forwarded_load(&mut ins);
                }
                new_ins.push(ins);
            });
        new_ins.extend(
            log_iter
                .peeking_take_while(|ist| ist.rpo_bid == rpo_u32)
                .filter_map(|ist| match ist.payload {
                    InsertPayload::Ins(i) => Some(i),
                    InsertPayload::Phi { .. } => None,
                }),
        );
        fn_.blks[bid].ins = new_ins;
    });

    if let Some(ctx) = dbg
        && ctx.is_enabled(DebugFlags::M)
    {
        let _ = writeln!(ctx.out, "\n> After load elimination:");
        let _ = print_fn(fn_, ctx.interner, ctx.out);
    }
}
