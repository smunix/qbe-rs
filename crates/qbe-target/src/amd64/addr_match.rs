//! Transparent algebraic AMD64 addressing-mode matcher (`amd64/isel.c:658-877`).

use qbe_ir::{Addr, Con, Fn, Ins, Op, Ref, SecondaryMap, TmpId};

/// Per-block SSA definition node for algebraic address matching (`Op::Add` and `Op::Mul` only).
#[derive(Copy, Clone, Eq, PartialEq, Debug, Default)]
pub enum DefNode {
    #[default]
    Other,
    Add(Ref, Ref),
    Mul(Ref, Ref),
}

/// Builds the per-block algebraic definition table; non-`Add`/`Mul` ops (including `Op::Shl`) stay opaque.
pub fn build_def_table(ins: &[Ins], ntmp: usize) -> SecondaryMap<TmpId, DefNode> {
    let mut defs = SecondaryMap::with_len_default(ntmp);
    ins.iter().for_each(|i| {
        if let Some(tid) = i.to.as_tmp() {
            let node = match i.op {
                Op::Add => DefNode::Add(i.arg[0], i.arg[1]),
                Op::Mul => DefNode::Mul(i.arg[0], i.arg[1]),
                _ => DefNode::Other,
            };
            defs.set(tid, node);
        }
    });
    defs
}

#[inline]
fn scale_val(r: Ref, fn_: &Fn) -> Option<u8> {
    let cid = r.as_con()?;
    let Con::Bits { bits, .. } = fn_.cons[cid] else {
        return None;
    };
    match bits as i64 {
        1 | 2 | 4 | 8 => Some(bits as u8),
        _ => None,
    }
}

#[inline]
fn def_of(r: Ref, defs: &SecondaryMap<TmpId, DefNode>) -> DefNode {
    r.as_tmp()
        .and_then(|tid| defs.get(tid).copied())
        .unwrap_or(DefNode::Other)
}

fn match_mul_is(r: Ref, defs: &SecondaryMap<TmpId, DefNode>, fn_: &Fn) -> Option<(Ref, Ref)> {
    let DefNode::Mul(a, b) = def_of(r, defs) else {
        return None;
    };
    if a.as_tmp().is_some() && scale_val(b, fn_).is_some() {
        Some((a, b))
    } else if b.as_tmp().is_some() && scale_val(a, fn_).is_some() {
        Some((b, a))
    } else {
        None
    }
}

fn match_pob(r: Ref, defs: &SecondaryMap<TmpId, DefNode>) -> Option<(Ref, Ref)> {
    let DefNode::Add(a, b) = def_of(r, defs) else {
        return None;
    };
    if a.as_con().is_some() && b.as_tmp().is_some() {
        Some((a, b))
    } else if b.as_con().is_some() && a.as_tmp().is_some() {
        Some((b, a))
    } else {
        None
    }
}

fn match_pbi1(r: Ref, defs: &SecondaryMap<TmpId, DefNode>) -> Option<(Ref, Ref)> {
    let DefNode::Add(a, b) = def_of(r, defs) else {
        return None;
    };
    if a.as_tmp().is_some() && b.as_tmp().is_some() {
        Some((a, b))
    } else {
        None
    }
}

fn match_pbis(r: Ref, defs: &SecondaryMap<TmpId, DefNode>, fn_: &Fn) -> Option<(Ref, Ref, Ref)> {
    let DefNode::Add(a, b) = def_of(r, defs) else {
        return None;
    };
    [(a, b), (b, a)].into_iter().find_map(|(lhs, rhs)| {
        if lhs.as_tmp().is_some() {
            let (idx, scale) = match_mul_is(rhs, defs, fn_)?;
            Some((lhs, idx, scale))
        } else {
            None
        }
    })
}

fn match_pois(r: Ref, defs: &SecondaryMap<TmpId, DefNode>, fn_: &Fn) -> Option<(Ref, Ref, Ref)> {
    let DefNode::Add(a, b) = def_of(r, defs) else {
        return None;
    };
    [(a, b), (b, a)].into_iter().find_map(|(lhs, rhs)| {
        if lhs.as_con().is_some() {
            let (idx, scale) = match_mul_is(rhs, defs, fn_)?;
            Some((lhs, idx, scale))
        } else {
            None
        }
    })
}

fn match_pobi1(r: Ref, defs: &SecondaryMap<TmpId, DefNode>) -> Option<(Ref, Ref, Ref)> {
    let DefNode::Add(a, b) = def_of(r, defs) else {
        return None;
    };
    [(a, b), (b, a)].into_iter().find_map(|(lhs, rhs)| {
        if lhs.as_con().is_some() {
            let (base, idx) = match_pbi1(rhs, defs)?;
            Some((lhs, base, idx))
        } else if lhs.as_tmp().is_some() {
            let (off, idx) = match_pob(rhs, defs)?;
            Some((off, lhs, idx))
        } else {
            None
        }
    })
}

fn match_pobis(
    r: Ref,
    defs: &SecondaryMap<TmpId, DefNode>,
    fn_: &Fn,
) -> Option<(Ref, Ref, Ref, Ref)> {
    let DefNode::Add(a, b) = def_of(r, defs) else {
        return None;
    };
    [(a, b), (b, a)].into_iter().find_map(|(lhs, rhs)| {
        if lhs.as_con().is_some() {
            let (base, idx, scale) = match_pbis(rhs, defs, fn_)?;
            return Some((lhs, base, idx, scale));
        }
        if let Some((idx, scale)) = match_mul_is(lhs, defs, fn_)
            && let Some((off, base)) = match_pob(rhs, defs)
        {
            return Some((off, base, idx, scale));
        }
        if lhs.as_tmp().is_some()
            && let Some((off, idx, scale)) = match_pois(rhs, defs, fn_)
        {
            return Some((off, lhs, idx, scale));
        }
        None
    })
}

fn adisp(
    offset: &mut Con,
    defs: &SecondaryMap<TmpId, DefNode>,
    mut r: Ref,
    fn_: &Fn,
    scale: i64,
) -> Ref {
    // §6 Loop Justification #9: iteratively peels additive constant chains (`base + c1 + c2`) via `add_con`.
    while !r.is_none() {
        let Some((con_ref, next_tmp)) = match_pob(r, defs) else {
            break;
        };
        let Some(cid) = con_ref.as_con() else {
            break;
        };
        if !offset.add_con(&fn_.cons[cid], scale) {
            break;
        }
        r = next_tmp;
    }
    r
}

/// Matches an AMD64 addressing mode (`Pobis -> Pobi1 -> Pbis -> Pois -> Pbi1`), folding displacements.
pub fn amatch(addr: &mut Addr, defs: &SecondaryMap<TmpId, DefNode>, r: Ref, fn_: &Fn) -> bool {
    if r.as_tmp().is_none() {
        return false;
    }

    let matched = match_pobis(r, defs, fn_)
        .or_else(|| match_pobi1(r, defs).map(|(o, b, i)| (o, b, i, Ref::None)))
        .or_else(|| match_pbis(r, defs, fn_).map(|(b, i, s)| (Ref::None, b, i, s)))
        .or_else(|| match_pois(r, defs, fn_).map(|(o, i, s)| (o, Ref::None, i, s)))
        .or_else(|| match_pbi1(r, defs).map(|(b, i)| (Ref::None, b, i, Ref::None)));

    let (ro, v1, ri_raw, rs) = matched.unwrap_or((Ref::None, r, Ref::None, Ref::None));

    let mut co = Con::Undef;
    let rb = adisp(&mut co, defs, v1, fn_, 1);

    if matched.is_none() && co != Con::Undef {
        let mut inner = Addr::default();
        if amatch(&mut inner, defs, rb, fn_) {
            if inner.offset.add_con(&co, 1) {
                *addr = inner;
                return true;
            }
            return false;
        }
    }

    if let Some(cid) = ro.as_con()
        && !co.add_con(&fn_.cons[cid], 1)
    {
        return false;
    }

    let s = scale_val(rs, fn_).unwrap_or(1);
    let ri = adisp(&mut co, defs, ri_raw, fn_, i64::from(s));
    *addr = Addr {
        offset: co,
        base: rb,
        index: ri,
        scale: s,
    };

    if let Some(ri_tid) = ri.as_tmp()
        && fn_.tmps[ri_tid].slot.is_some()
    {
        let rb_has_slot = rb.as_tmp().is_some_and(|tid| fn_.tmps[tid].slot.is_some());
        if addr.scale != 1 || rb_has_slot {
            return false;
        }
        addr.base = ri;
        addr.index = rb;
    }

    if let Some(base_tid) = addr.base.as_tmp()
        && let Some(slot) = fn_.tmps[base_tid].slot
    {
        addr.base = Ref::Slot(slot);
    }

    true
}
