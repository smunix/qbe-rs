//! Pointer alias and stack-slot escape analysis (`alias.c`).

use qbe_ir::{Alias, AliasInfo, AliasKind, CfgInfo, Con, Fn, Op, Ref, SecondaryMap, TmpId};

/// Result of querying aliasing between two memory ranges (`all.h:NoAlias/MayAlias/MustAlias`).
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub enum AliasResult {
    NoAlias,
    MayAlias,
    MustAlias,
}

impl AliasResult {
    #[inline]
    pub const fn may_alias(self) -> bool {
        !matches!(self, Self::NoAlias)
    }
}

fn get_alias_from_map(r: Ref, fn_: &Fn, aliases_map: &SecondaryMap<TmpId, Alias>) -> Alias {
    match r {
        Ref::Tmp(tid) => {
            let mut a = aliases_map[tid];
            if a.kind.is_stack()
                && let Some(slot_tid) = a.slot
            {
                a.kind = aliases_map[slot_tid].kind;
            }
            debug_assert_ne!(a.kind, AliasKind::Bot);
            a
        }
        Ref::Con(cid) => match fn_.cons[cid] {
            Con::Addr { sym, offset } => Alias {
                kind: AliasKind::Sym,
                base: None,
                offset,
                sym: Some(sym),
                loc_size: 0,
                loc_mask: 0,
                slot: None,
            },
            Con::Bits { bits, .. } => Alias {
                kind: AliasKind::Con,
                base: None,
                offset: bits as i64,
                sym: None,
                loc_size: 0,
                loc_mask: 0,
                slot: None,
            },
            Con::Undef => Alias {
                kind: AliasKind::Con,
                base: None,
                offset: 0,
                sym: None,
                loc_size: 0,
                loc_mask: 0,
                slot: None,
            },
        },
        other => unreachable!("get_alias expects Ref::Tmp or Ref::Con, got {other:?}"),
    }
}

/// Resolves the up-to-date `Alias` for `r`, refreshing stack escape state via `Alias.slot` (`alias.c:getalias`).
pub fn get_alias(r: Ref, fn_: &Fn, alias_info: &AliasInfo) -> Alias {
    get_alias_from_map(r, fn_, &alias_info.aliases)
}

/// Computes aliasing between `[p + op, p + op + sp)` and `[q, q + sq)`, returning `(result, delta)` (`alias.c:alias`).
pub fn aliases(
    p: Ref,
    op: i32,
    sp: i32,
    q: Ref,
    sq: i32,
    fn_: &Fn,
    alias_info: &AliasInfo,
) -> (AliasResult, i32) {
    let mut ap = get_alias(p, fn_, alias_info);
    let aq = get_alias(q, fn_, alias_info);
    ap.offset = ap.offset.wrapping_add(i64::from(op));
    let delta = ap.offset.wrapping_sub(aq.offset) as i32;
    let ap_off = i128::from(ap.offset);
    let aq_off = i128::from(aq.offset);
    let ovlap = ap_off < aq_off + i128::from(sq) && aq_off < ap_off + i128::from(sp);

    if ap.kind.is_stack() && aq.kind.is_stack() {
        return if ap.base == aq.base && ovlap {
            (AliasResult::MustAlias, delta)
        } else {
            (AliasResult::NoAlias, delta)
        };
    }

    if ap.kind == AliasKind::Sym && aq.kind == AliasKind::Sym {
        if ap.sym != aq.sym {
            return (AliasResult::MayAlias, delta);
        }
        return if ovlap {
            (AliasResult::MustAlias, delta)
        } else {
            (AliasResult::NoAlias, delta)
        };
    }

    if (ap.kind == AliasKind::Con && aq.kind == AliasKind::Con)
        || (ap.kind == aq.kind && ap.base.is_some() && ap.base == aq.base)
    {
        debug_assert!(matches!(ap.kind, AliasKind::Con | AliasKind::Unk));
        return if ovlap {
            (AliasResult::MustAlias, delta)
        } else {
            (AliasResult::NoAlias, delta)
        };
    }

    if (ap.kind == AliasKind::Unk && aq.kind != AliasKind::Loc)
        || (aq.kind == AliasKind::Unk && ap.kind != AliasKind::Loc)
    {
        return (AliasResult::MayAlias, delta);
    }

    (AliasResult::NoAlias, delta)
}

/// Returns `true` if `r` may be accessed through an unknown pointer or across calls (`alias.c:escapes`).
pub fn escapes(r: Ref, alias_info: &AliasInfo) -> bool {
    let Some(tid) = r.as_tmp() else {
        return true;
    };
    let a = alias_info.aliases[tid];
    !a.kind.is_stack()
        || a.slot
            .is_some_and(|slot_tid| alias_info.aliases[slot_tid].kind == AliasKind::Esc)
}

fn mark_escape(r: Ref, aliases_map: &mut SecondaryMap<TmpId, Alias>) {
    if let Some(tid) = r.as_tmp() {
        let a = aliases_map[tid];
        if a.kind.is_stack()
            && let Some(slot_tid) = a.slot
        {
            aliases_map[slot_tid].kind = AliasKind::Esc;
        }
    }
}

fn record_store(r: Ref, sz: usize, aliases_map: &mut SecondaryMap<TmpId, Alias>) {
    if let Some(tid) = r.as_tmp() {
        let a = aliases_map[tid];
        if let Some(slot_tid) = a.slot {
            debug_assert!(a.kind.is_stack());
            let off = a.offset;
            let mask = if sz >= 64 || !(0..64).contains(&off) {
                u64::MAX
            } else {
                ((1u64 << sz) - 1) << (off as u32)
            };
            aliases_map[slot_tid].loc_mask |= mask;
        }
    }
}

/// Computes pointer alias classes, written byte masks, and stack escapes across `fn_.rpo` (`alias.c:fillalias`).
pub fn fillalias(fn_: &Fn, _cfg: &CfgInfo) -> AliasInfo {
    let mut aliases_map: SecondaryMap<TmpId, Alias> =
        SecondaryMap::with_len(fn_.tmps.len(), Alias::default());

    fn_.rpo.iter().copied().for_each(|bid| {
        let blk = &fn_.blks[bid];
        blk.phis
            .iter()
            .filter(|phi| !phi.is_dead())
            .for_each(|phi| {
                if let Some(tid) = phi.to.as_tmp() {
                    debug_assert_eq!(aliases_map[tid].kind, AliasKind::Bot);
                    aliases_map[tid] = Alias {
                        kind: AliasKind::Unk,
                        base: Some(tid),
                        offset: 0,
                        sym: None,
                        loc_size: 0,
                        loc_mask: 0,
                        slot: None,
                    };
                }
            });

        blk.ins.iter().enumerate().for_each(|(idx, &ins)| {
            if ins.op == Op::Blit1 {
                return;
            }
            let dst_tid = ins.to.as_tmp();
            if let Some(tid) = dst_tid {
                debug_assert_eq!(aliases_map[tid].kind, AliasKind::Bot);
                aliases_map[tid] = if ins.op.is_alloc() {
                    let loc_size = ins.arg[0]
                        .as_con()
                        .and_then(|cid| match fn_.cons[cid] {
                            Con::Bits { bits, .. } => {
                                let x = bits as i64;
                                (0..=64).contains(&x).then_some(x as i32)
                            }
                            _ => None,
                        })
                        .unwrap_or(-1);
                    Alias {
                        kind: AliasKind::Loc,
                        base: Some(tid),
                        offset: 0,
                        sym: None,
                        loc_size,
                        loc_mask: 0,
                        slot: Some(tid),
                    }
                } else {
                    Alias {
                        kind: AliasKind::Unk,
                        base: Some(tid),
                        offset: 0,
                        sym: None,
                        loc_size: 0,
                        loc_mask: 0,
                        slot: None,
                    }
                };
            }

            if ins.op == Op::Copy
                && let Some(tid) = dst_tid
            {
                aliases_map[tid] = get_alias_from_map(ins.arg[0], fn_, &aliases_map);
            }

            if ins.op == Op::Add
                && let Some(tid) = dst_tid
            {
                let a0 = get_alias_from_map(ins.arg[0], fn_, &aliases_map);
                let a1 = get_alias_from_map(ins.arg[1], fn_, &aliases_map);
                if a0.kind == AliasKind::Con {
                    let mut combined = a1;
                    combined.offset = combined.offset.wrapping_add(a0.offset);
                    aliases_map[tid] = combined;
                } else if a1.kind == AliasKind::Con {
                    let mut combined = a0;
                    combined.offset = combined.offset.wrapping_add(a1.offset);
                    aliases_map[tid] = combined;
                }
            }

            if (ins.to.is_none()
                || dst_tid.is_some_and(|tid| aliases_map[tid].kind == AliasKind::Unk))
                && ins.op != Op::Blit0
            {
                if !ins.op.is_load() {
                    mark_escape(ins.arg[0], &mut aliases_map);
                }
                if !ins.op.is_store() && ins.op != Op::Argc {
                    mark_escape(ins.arg[1], &mut aliases_map);
                }
            }

            if ins.op == Op::Blit0 {
                let blit1 = blk.ins[idx + 1];
                debug_assert_eq!(blit1.op, Op::Blit1);
                let sz = blit1.arg[0]
                    .as_int()
                    .expect("Blit1 arg[0] must be Ref::Int")
                    .unsigned_abs() as usize;
                record_store(ins.arg[1], sz, &mut aliases_map);
            }

            if let Some(sz) = ins.store_size() {
                record_store(ins.arg[1], usize::from(sz), &mut aliases_map);
            }
        });

        if blk.jmp.kind != qbe_ir::JmpKind::Retc {
            mark_escape(blk.jmp.arg, &mut aliases_map);
        }
    });

    // Phi arguments can originate from back-edges whose alias entries are only known after the RPO sweep.
    fn_.rpo.iter().copied().for_each(|bid| {
        fn_.blks[bid]
            .phis
            .iter()
            .filter(|phi| !phi.is_dead())
            .for_each(|phi| {
                phi.args
                    .iter()
                    .copied()
                    .for_each(|(_, arg)| mark_escape(arg, &mut aliases_map));
            });
    });

    AliasInfo {
        aliases: aliases_map,
    }
}
