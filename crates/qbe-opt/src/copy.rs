//! Algebraic copy detection, width analysis, and narrow-parameter extension hoisting (`copy.c`).

use std::collections::HashMap;

use itertools::Itertools;
use qbe_ir::{
    BlkId, Cls, DomInfo, Fn, Idx, Ins, JmpKind, LoopInfo, Op, Phi, PhiIdx, Ref, UseInfo, UseSite,
    ValCls, Width,
};

use crate::gvn::zeroval;

#[derive(Copy, Clone)]
struct ExtInfo {
    zext: bool,
    nopw: i32,
    usew: i32,
}

#[inline]
const fn ext_info(op: Op) -> Option<ExtInfo> {
    match op {
        Op::Extsb => Some(ExtInfo {
            zext: false,
            nopw: 7,
            usew: 8,
        }),
        Op::Extub => Some(ExtInfo {
            zext: true,
            nopw: 8,
            usew: 8,
        }),
        Op::Extsh => Some(ExtInfo {
            zext: false,
            nopw: 15,
            usew: 16,
        }),
        Op::Extuh => Some(ExtInfo {
            zext: true,
            nopw: 16,
            usew: 16,
        }),
        Op::Extsw => Some(ExtInfo {
            zext: false,
            nopw: 31,
            usew: 32,
        }),
        Op::Extuw => Some(ExtInfo {
            zext: true,
            nopw: 32,
            usew: 32,
        }),
        _ => None,
    }
}

#[inline]
const fn bitwidth(v: u64) -> i32 {
    (64 - v.leading_zeros()) as i32
}

#[inline]
const fn ext_copy_mask(width: Width) -> u8 {
    match width {
        Width::Full => 0,
        Width::Sb => (1 << 1) | (1 << 3) | (1 << 5),
        Width::Ub => (1 << 2) | (1 << 4) | (1 << 6),
        Width::Sh => (1 << 3) | (1 << 5),
        Width::Uh => (1 << 4) | (1 << 6),
        Width::Sw => 1 << 5,
        Width::Uw => 1 << 6,
    }
}

fn uwl(
    fn_: &Fn,
    uses: &UseInfo,
    r: Ref,
    w: i32,
    visited: &mut HashMap<(BlkId, PhiIdx), i32>,
) -> bool {
    let Some(tid) = r.as_tmp() else {
        return false;
    };
    let use_list = uses
        .tmps
        .get(tid)
        .map_or(&[][..], |entry| entry.uses.as_slice());

    use_list.iter().all(|&site| match site {
        UseSite::Phi(bid, pidx) => {
            let p = &fn_.blks[bid].phis[pidx.as_usize()];
            // Tombstoned phis already migrated their uses onto their replacement temporary.
            if visited.get(&(bid, pidx)).copied().unwrap_or(0) != 0 || p.is_dead() {
                return true;
            }
            visited.insert((bid, pidx), 1);
            uwl(fn_, uses, p.to, w, visited)
        }
        UseSite::Ins(bid, iidx) => {
            let ins = &fn_.blks[bid].ins[iidx.as_usize()];
            if ins.op == Op::Copy && uwl(fn_, uses, ins.to, w, visited) {
                return true;
            }
            if let Some(e) = ext_info(ins.op) {
                if e.usew <= w {
                    return true;
                }
                if uwl(fn_, uses, ins.to, w, visited) {
                    return true;
                }
            }
            if ins.op == Op::And {
                let rc = if ins.arg[0] == r {
                    Some(ins.arg[1])
                } else if ins.arg[1] == r {
                    Some(ins.arg[0])
                } else {
                    None
                };
                if let Some(rc) = rc
                    && let Some(v) = fn_.is_con_bits(rc)
                    && bitwidth(v as u64) <= w
                {
                    return true;
                }
            }
            false
        }
        UseSite::Jmp(_) => false,
    })
}

fn use_width_le(fn_: &Fn, uses: &UseInfo, r: Ref, w: i32) -> bool {
    let mut visited = HashMap::new();
    uwl(fn_, uses, r, w, &mut visited)
}

fn dwl(
    fn_: &Fn,
    uses: &UseInfo,
    r: Ref,
    w: i32,
    visited: &mut HashMap<(BlkId, PhiIdx), i32>,
) -> bool {
    if let Some(v) = fn_.is_con_bits(r)
        && bitwidth(v as u64) <= w
    {
        return true;
    }
    if w <= 0 {
        return false;
    }
    let Some(tid) = r.as_tmp() else {
        return false;
    };
    if fn_.tmps[tid].cls != Cls::Kw {
        return false;
    }
    let Some(tu) = uses.tmps.get(tid) else {
        return false;
    };

    let Some((dbid, diidx)) = tu.def else {
        let Some(def_blk) = tu.def_blk else {
            return false;
        };
        let Some((pidx_usize, phi)) = fn_.blks[def_blk]
            .phis
            .iter()
            .enumerate()
            .find(|(_, p)| !p.is_dead() && p.to == r)
        else {
            return false;
        };
        let key = (def_blk, PhiIdx::from_index(pidx_usize));
        let prev = visited.get(&key).copied().unwrap_or(0);
        if prev != 0 && prev <= w {
            return true;
        }
        visited.insert(key, w);
        return phi
            .args
            .iter()
            .all(|&(_, arg)| dwl(fn_, uses, arg, w, visited));
    };

    let ins = &fn_.blks[dbid].ins[diidx.as_usize()];
    if ins.op == Op::Copy {
        return dwl(fn_, uses, ins.arg[0], w, visited);
    }
    if matches!(ins.op, Op::Shr | Op::Sar) {
        let mut next_w = w;
        if let Some(v) = fn_.is_con_bits(ins.arg[1])
            && 0 < v
            && v <= 32
        {
            if ins.op == Op::Shr && i64::from(w) + v >= 32 {
                return true;
            }
            if w < 32 {
                let sum = w + (v as i32);
                next_w = if ins.op == Op::Sar {
                    31.min(sum)
                } else {
                    32.min(sum)
                };
            }
        }
        return dwl(fn_, uses, ins.arg[0], next_w, visited);
    }
    if ins.op.is_cmp().is_some() {
        return w >= 1;
    }
    if ins.op == Op::And {
        return dwl(fn_, uses, ins.arg[0], w, visited) || dwl(fn_, uses, ins.arg[1], w, visited);
    }
    if matches!(ins.op, Op::Or | Op::Xor) {
        return dwl(fn_, uses, ins.arg[0], w, visited) && dwl(fn_, uses, ins.arg[1], w, visited);
    }
    if let Some(e) = ext_info(ins.op) {
        if e.zext && e.usew <= w {
            return true;
        }
        return dwl(fn_, uses, ins.arg[0], w.min(e.nopw), visited);
    }
    false
}

fn def_width_le(fn_: &Fn, uses: &UseInfo, r: Ref, w: i32) -> bool {
    let mut visited = HashMap::new();
    dwl(fn_, uses, r, w, &mut visited)
}

#[inline]
fn is_w1(fn_: &Fn, uses: &UseInfo, r: Ref) -> bool {
    def_width_le(fn_, uses, r, 1)
}

/// Inserts early `extub`/`extuh` on narrow `start` parameters when loops are present (`copy.c:narrowpars`).
pub fn narrowpars(fn_: &mut Fn, loops: &LoopInfo, uses: &UseInfo) {
    let has_loop = fn_.rpo.iter().copied().any(|bid| loops.weight[bid] > 1);
    if !has_loop || fn_.blks.is_empty() {
        return;
    }

    let start = fn_.start;
    let npar = fn_.blks[start]
        .ins
        .iter()
        .take_while(|ins| ins.op.is_par())
        .count();
    if npar == 0 {
        return;
    }

    let exts: Vec<Ins> = (0..npar)
        .map(|idx| {
            let ins = fn_.blks[start].ins[idx];
            if ins.cls == ValCls::Kw && use_width_le(fn_, uses, ins.to, 16) {
                let ext_op = if use_width_le(fn_, uses, ins.to, 8) {
                    Op::Extub
                } else {
                    Op::Extuh
                };
                let orig_to = ins.to;
                let fresh = Ref::Tmp(fn_.new_tmp(Some("vw"), ins.cls.as_cls()));
                fn_.blks[start].ins[idx].to = fresh;
                Ins::new(ext_op, ins.cls, orig_to, fresh, Ref::None)
            } else {
                Ins::nop()
            }
        })
        .collect();

    fn_.blks[start].ins.splice(npar..npar, exts);
}

/// Detects when `ins` simplifies directly to an existing operand or constant (`copy.c:copyref`).
pub fn copyref(
    fn_: &Fn,
    bid: BlkId,
    ins: &Ins,
    dom: &DomInfo,
    uses: &UseInfo,
    con01: [Ref; 2],
) -> Ref {
    if ins.op == Op::Copy {
        return ins.arg[0];
    }

    let flags = ins.op.flags();

    if flags.has_id()
        && ins.cls.kbase() == 0
        && ins.arg[1] == con01[usize::from(flags.id_val_one())]
        && (!flags.cmp_eq_wl() || is_w1(fn_, uses, ins.arg[0]))
    {
        return ins.arg[0];
    }

    if flags.idemp() && ins.arg[0] == ins.arg[1] {
        return ins.arg[0];
    }

    if (flags.cmp_eq_wl() || flags.cmp_lgte_wl()) && ins.arg[0] == ins.arg[1] {
        return con01[usize::from(flags.eq_val_one())];
    }

    if flags.cmp_eq_wl()
        && ins.arg[1] == Ref::CON_Z
        && let Some(z) = zeroval(fn_, bid, ins.arg[0], ins.arg_cls(0), dom, uses)
    {
        return con01[usize::from(flags.eq_val_one()) ^ usize::from(z) ^ 1];
    }

    if ins.op == Op::And
        && let Some(v) = fn_.is_con_bits(ins.arg[1])
        && v > 0
        && (v.wrapping_add(1) & v) == 0
        && def_width_le(fn_, uses, ins.arg[0], bitwidth(v as u64))
    {
        return ins.arg[0];
    }

    if ins.cls == ValCls::Kw && matches!(ins.op, Op::Extsw | Op::Extuw) {
        return ins.arg[0];
    }

    if let Some(e) = ext_info(ins.op)
        && let Some(tid) = ins.arg[0].as_tmp()
    {
        let t = &fn_.tmps[tid];
        debug_assert_eq!(t.cls.kbase(), Some(0));

        // Do not replace a wide extension with a narrower temporary.
        if ins.cls.is_wide() && !t.cls.is_wide() {
            return Ref::None;
        }

        let w_bit = 1u8 << (1 + ((ins.op as u16) - (Op::Extsb as u16)) as u8);
        if (w_bit & ext_copy_mask(t.width)) != 0 {
            return ins.arg[0];
        }

        // Preserve parameter extensions inserted by `narrowpars` so downstream extensions simplify.
        let def_is_par = uses
            .tmps
            .get(tid)
            .and_then(|u| u.def)
            .is_some_and(|(db, di)| fn_.blks[db].ins[di.as_usize()].op.is_par());
        if !def_is_par && use_width_le(fn_, uses, ins.to, e.usew) {
            return ins.arg[0];
        }

        if def_width_le(fn_, uses, ins.arg[0], e.nopw) {
            return ins.arg[0];
        }
    }

    Ref::None
}

fn phi_eq(pa: &Phi, pb: &Phi) -> bool {
    pa.args.len() == pb.args.len()
        && pa
            .args
            .iter()
            .all(|&(pred, arg)| pb.arg_for(pred) == Some(arg))
}

/// Detects when `fn_.blks[bid].phis[phi_idx]` is redundant with an existing value (`copy.c:phicopyref`).
pub fn phicopyref(
    fn_: &Fn,
    bid: BlkId,
    phi_idx: usize,
    dom: &DomInfo,
    uses: &UseInfo,
    con01: [Ref; 2],
) -> Ref {
    let phis = &fn_.blks[bid].phis;
    let p = &phis[phi_idx];
    if p.is_dead() {
        return Ref::None;
    }

    match p
        .args
        .iter()
        .copied()
        .filter_map(|(_, arg)| (arg != p.to).then_some(arg))
        .all_equal_value()
    {
        Ok(r) => return r,
        Err(err) if err.0.is_none() => return Ref::None,
        Err(_) => {}
    }

    // DR3-1: skip tombstoned phis (`to == Ref::None` or empty `args`) while `Vec<Phi>` indices stay pinned.
    if let Some(prev) = phis[..phi_idx]
        .iter()
        .filter(|p1| !p1.is_dead())
        .find(|p1| phi_eq(p1, p))
    {
        return prev.to;
    }

    let Some(d) = dom.idom[bid] else {
        return Ref::None;
    };
    let dblk = &fn_.blks[d];
    if p.args.len() != 2 || dblk.jmp.kind != JmpKind::Jnz || !is_w1(fn_, uses, dblk.jmp.arg) {
        return Ref::None;
    }

    let (s0, s1) = p.args.iter().fold((None, None), |(s0, s1), &(pred, arg)| {
        (
            if arg == con01[0] { Some(pred) } else { s0 },
            if arg == con01[1] { Some(pred) } else { s1 },
        )
    });

    if dblk.s1 == s1
        && dblk.s2 == s0
        && let (Some(ds1), Some(ds2)) = (dblk.s1, dblk.s2)
        && fn_.blks[ds1].jmp.kind == JmpKind::Jmp
        && fn_.blks[ds2].jmp.kind == JmpKind::Jmp
    {
        return dblk.jmp.arg;
    }

    Ref::None
}
