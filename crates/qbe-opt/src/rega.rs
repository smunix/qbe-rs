//! Decoupled SSA register allocation and unbounded parallel-move lowering (`rega.c`).

use std::io::{self, Write};

use itertools::Itertools;
use qbe_ir::{
    Addr, BitSet, Blk, BlkId, CfgInfo, CompileError, DebugCtx, DebugFlags, Fn, Idx, IndexVec, Ins,
    InsBuf, Jmp, JmpKind, LoopInfo, MemId, Op, Ref, RegInfo, RegLiveInfo, SecondaryMap, TMP0,
    TargetSpec, Tmp, TmpId, ValCls, print_fn,
};

use crate::live::{kbase, low64_mask};
use crate::ssa::phicls;

/// Single transfer in a parallel-move graph (`rega.c:pm`).
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub(crate) struct Pmove {
    pub(crate) src: Ref,
    pub(crate) dst: Ref,
    pub(crate) cls: ValCls,
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum PmStat {
    ToMove,
    Moving,
    Moved,
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum SharedReg {
    Unseen,
    Single(u8),
    Conflict,
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum OperandSlot {
    Arg(usize),
    MemBase(MemId),
    MemIndex(MemId),
}

#[derive(Clone)]
struct RMap {
    t: [u32; TMP0 as usize],
    r: [u8; TMP0 as usize],
    w: [Option<TmpId>; TMP0 as usize],
    b: BitSet,
    n: usize,
}

impl RMap {
    fn new(ntmp: usize) -> Self {
        Self {
            t: [0; TMP0 as usize],
            r: [0; TMP0 as usize],
            w: [None; TMP0 as usize],
            b: BitSet::new(ntmp),
            n: 0,
        }
    }

    fn reset(&mut self) {
        self.n = 0;
        self.b.clear_all();
        self.w = [None; TMP0 as usize];
    }

    fn rfind(&self, tid: TmpId) -> Option<u8> {
        self.t[..self.n]
            .iter()
            .position(|&x| x == tid.as_u32())
            .map(|i| self.r[i])
    }

    fn rref(&self, tid: TmpId, tmps: &IndexVec<TmpId, Tmp>) -> Result<Ref, CompileError> {
        if let Some(r) = self.rfind(tid) {
            return Ok(Ref::Tmp(TmpId(u32::from(r))));
        }
        tmps[tid]
            .slot
            .map(Ref::Slot)
            .ok_or_else(|| CompileError::Internal {
                pass: "rega",
                message: format!("temporary %{} should have spilled", tmps[tid].name),
            })
    }

    fn radd(
        &mut self,
        tid: TmpId,
        r: u8,
        reg_info: &RegInfo,
        regu: &mut u64,
    ) -> Result<(), CompileError> {
        let valid_tmp = tid.as_u32() >= TMP0 || tid.as_u32() == u32::from(r);
        let in_gpr = r >= reg_info.gpr0 && r < reg_info.gpr0 + reg_info.ngpr;
        let in_fpr = r >= reg_info.fpr0 && r < reg_info.fpr0 + reg_info.nfpr;
        if !valid_tmp || (!in_gpr && !in_fpr) {
            return Err(CompileError::Internal {
                pass: "rega",
                message: format!("invalid register mapping ({tid:?}, R{r})"),
            });
        }
        if self.b.contains(tid.index()) || self.b.contains(usize::from(r)) {
            return Err(CompileError::Internal {
                pass: "rega",
                message: format!("duplicate register mapping ({tid:?}, R{r})"),
            });
        }
        if self.n >= (TMP0 as usize) || self.n >= usize::from(reg_info.ngpr + reg_info.nfpr) {
            return Err(CompileError::Internal {
                pass: "rega",
                message: "too many register mappings".into(),
            });
        }
        self.b.set(tid.index());
        self.b.set(usize::from(r));
        self.t[self.n] = tid.as_u32();
        self.r[self.n] = r;
        self.n += 1;
        *regu |= 1u64 << r;
        Ok(())
    }

    fn rfree(&mut self, tid: TmpId, rglob: u64) -> Option<u8> {
        debug_assert!(tid.as_u32() >= TMP0 || ((1u64 << tid.as_u32()) & rglob) == 0);
        if !self.b.contains(tid.index()) {
            return None;
        }
        let pos = self.t[..self.n].iter().position(|&x| x == tid.as_u32())?;
        let r = self.r[pos];
        self.b.clear(tid.index());
        self.b.clear(usize::from(r));
        self.n -= 1;
        self.t.copy_within((pos + 1)..=self.n, pos);
        self.r.copy_within((pos + 1)..=self.n, pos);
        debug_assert!(tid.as_u32() >= TMP0 || tid.as_u32() == u32::from(r));
        Some(r)
    }
}

struct RegaCtx<'a> {
    tmps: &'a mut IndexVec<TmpId, Tmp>,
    mems: &'a mut IndexVec<MemId, Addr>,
    visit: &'a mut SecondaryMap<TmpId, Option<u8>>,
    reg_info: RegInfo,
    regu: u64,
    loop_w: i32,
    stmov: u32,
}

#[inline]
fn regcpy(ins: &Ins) -> bool {
    ins.op == Op::Copy && ins.arg[0].is_reg()
}

fn hint_reg(tid: TmpId, tmps: &mut IndexVec<TmpId, Tmp>) -> Option<u8> {
    let root = phicls(tid, tmps);
    tmps[root].hint.reg
}

fn sethint(
    tid: TmpId,
    r: u8,
    loop_w: i32,
    tmps: &mut IndexVec<TmpId, Tmp>,
    visit: &mut SecondaryMap<TmpId, Option<u8>>,
) {
    let root = phicls(tid, tmps);
    if tmps[root].hint.reg.is_none() || tmps[root].hint.weight > loop_w {
        tmps[root].hint.reg = Some(r);
        tmps[root].hint.weight = loop_w;
        visit[tid] = None;
    }
}

fn ralloctry(
    m: &mut RMap,
    tid: TmpId,
    try_only: bool,
    ctx: &mut RegaCtx<'_>,
) -> Result<Option<Ref>, CompileError> {
    if tid.as_u32() < TMP0 {
        if !m.b.contains(tid.index()) {
            return Err(CompileError::Internal {
                pass: "rega",
                message: format!("physical register R{} not live in RMap", tid.as_u32()),
            });
        }
        return Ok(Some(Ref::Tmp(tid)));
    }
    if m.b.contains(tid.index()) {
        let r = m.rfind(tid).ok_or_else(|| CompileError::Internal {
            pass: "rega",
            message: format!(
                "temporary %{} marked live but missing from RMap",
                ctx.tmps[tid].name
            ),
        })?;
        return Ok(Some(Ref::Tmp(TmpId(u32::from(r)))));
    }

    let preferred = ctx.visit[tid]
        .filter(|&r| !m.b.contains(usize::from(r)))
        .or_else(|| hint_reg(tid, ctx.tmps).filter(|&r| !m.b.contains(usize::from(r))));

    let chosen = match preferred {
        Some(r) => r,
        None => {
            if try_only {
                return Ok(None);
            }
            let root = phicls(tid, ctx.tmps);
            let regs = ctx.tmps[root].hint.avoid | low64_mask(&m.b);
            let (r0, r1) = if kbase(ctx.tmps[tid].cls) == 0 {
                (ctx.reg_info.gpr0, ctx.reg_info.gpr0 + ctx.reg_info.ngpr)
            } else {
                (ctx.reg_info.fpr0, ctx.reg_info.fpr0 + ctx.reg_info.nfpr)
            };
            (r0..r1)
                .find(|&r| (regs & (1u64 << r)) == 0)
                .or_else(|| (r0..r1).find(|&r| !m.b.contains(usize::from(r))))
                .ok_or_else(|| CompileError::Internal {
                    pass: "rega",
                    message: "no more regs".into(),
                })?
        }
    };

    m.radd(tid, chosen, &ctx.reg_info, &mut ctx.regu)?;
    sethint(tid, chosen, ctx.loop_w, ctx.tmps, ctx.visit);
    ctx.visit[tid] = Some(chosen);
    if let Some(h) = hint_reg(tid, ctx.tmps)
        && h != chosen
    {
        m.w[usize::from(h)] = Some(tid);
    }
    Ok(Some(Ref::Tmp(TmpId(u32::from(chosen)))))
}

#[inline]
fn ralloc(m: &mut RMap, tid: TmpId, ctx: &mut RegaCtx<'_>) -> Result<Ref, CompileError> {
    ralloctry(m, tid, false, ctx)?.ok_or_else(|| CompileError::Internal {
        pass: "rega",
        message: "no more regs".into(),
    })
}

fn widen_val_cls(a: ValCls, b: ValCls) -> Result<ValCls, CompileError> {
    if a.kbase() != b.kbase() {
        return Err(CompileError::Internal {
            pass: "rega",
            message: format!("parallel move class base mismatch: {a:?} vs {b:?}"),
        });
    }
    Ok(match (a, b) {
        (ValCls::Kw, ValCls::Kw) => ValCls::Kw,
        (ValCls::Kw | ValCls::Kl, ValCls::Kl) | (ValCls::Kl, ValCls::Kw) => ValCls::Kl,
        (ValCls::Ks, ValCls::Ks) => ValCls::Ks,
        (ValCls::Ks | ValCls::Kd, ValCls::Kd) | (ValCls::Kd, ValCls::Ks) => ValCls::Kd,
        _ => unreachable!(),
    })
}

fn pmrec(
    pm: &[Pmove],
    status: &mut [PmStat],
    start: usize,
    k: &mut ValCls,
    out: &mut InsBuf,
) -> Result<(), CompileError> {
    let mut chain: Vec<usize> = Vec::new();
    let mut cur = start;
    let mut cycle_start: Option<usize> = None;

    // §6 Loop Justification #8: 3-color DFS parallel-move cycle breaker over dynamic Vec<Pmove>.
    while status[cur] == PmStat::ToMove {
        if pm[cur].src == pm[cur].dst {
            status[cur] = PmStat::Moved;
            break;
        }
        *k = widen_val_cls(*k, pm[cur].cls)?;
        status[cur] = PmStat::Moving;
        chain.push(cur);
        match pm.iter().position(|entry| entry.dst == pm[cur].src) {
            Some(j) if status[j] == PmStat::ToMove => {
                cur = j;
            }
            Some(j) if status[j] == PmStat::Moving => {
                cycle_start = Some(j);
                break;
            }
            _ => break,
        }
    }

    let mut in_cycle = cycle_start;
    chain.into_iter().rev().for_each(|idx| {
        if in_cycle == Some(idx) {
            in_cycle = None;
        } else if in_cycle.is_some() {
            out.emit(Ins::new(Op::Swap, *k, Ref::None, pm[idx].src, pm[idx].dst));
        } else {
            out.emit(Ins::new(
                Op::Copy,
                pm[idx].cls,
                pm[idx].dst,
                pm[idx].src,
                Ref::None,
            ));
        }
        status[idx] = PmStat::Moved;
    });

    Ok(())
}

/// Lowers an unbounded slice of parallel moves into `Op::Copy`/`Op::Swap` instructions (`rega.c:pmgen`).
pub(crate) fn pmgen(pm: &[Pmove], out: &mut InsBuf) -> Result<(), CompileError> {
    let mut status = vec![PmStat::ToMove; pm.len()];
    (0..pm.len()).try_for_each(|i| -> Result<(), CompileError> {
        if status[i] == PmStat::ToMove {
            let mut k = pm[i].cls;
            pmrec(pm, &mut status, i, &mut k, out)?;
        }
        Ok(())
    })
}

fn move_reg(r: u8, to: Ref, m: &mut RMap, ctx: &mut RegaCtx<'_>) -> Result<(), CompileError> {
    let r1 = match to.as_tmp() {
        None => None,
        Some(tid) => m.rfree(tid, ctx.reg_info.rglob),
    };
    if m.b.contains(usize::from(r)) {
        debug_assert_ne!(r1, Some(r));
        let pos =
            m.r[..m.n]
                .iter()
                .position(|&x| x == r)
                .ok_or_else(|| CompileError::Internal {
                    pass: "rega",
                    message: format!("register R{r} marked busy but missing from RMap"),
                })?;
        let t = TmpId(m.t[pos]);
        m.rfree(t, ctx.reg_info.rglob);
        m.b.set(usize::from(r));
        ralloc(m, t, ctx)?;
        m.b.clear(usize::from(r));
    }
    let t = to.as_tmp().unwrap_or(TmpId(u32::from(r)));
    m.radd(t, r, &ctx.reg_info, &mut ctx.regu)
}

fn emit_pm_transition(
    m: &RMap,
    m0: &RMap,
    tmps: &IndexVec<TmpId, Tmp>,
    buf: &mut InsBuf,
) -> Result<(), CompileError> {
    let pm: Vec<Pmove> = (0..m.n)
        .filter_map(|n| {
            let tid = TmpId(m.t[n]);
            let r1 = m.r[n];
            let cls = ValCls::try_from(tmps[tid].cls).unwrap_or(ValCls::Kw);
            if let Some(r) = m0.rfind(tid) {
                Some(Pmove {
                    src: Ref::Tmp(TmpId(u32::from(r1))),
                    dst: Ref::Tmp(TmpId(u32::from(r))),
                    cls,
                })
            } else {
                tmps[tid].slot.map(|s| Pmove {
                    src: Ref::Tmp(TmpId(u32::from(r1))),
                    dst: Ref::Slot(s),
                    cls,
                })
            }
        })
        .collect();
    pmgen(&pm, buf)
}

fn dopm<T: TargetSpec>(
    old_ins: &[Ins],
    idx: usize,
    m: &mut RMap,
    ctx: &mut RegaCtx<'_>,
    target: &T,
    buf: &mut InsBuf,
) -> Result<(usize, bool), CompileError> {
    let m0 = m.clone();
    let i1 = idx + 1;
    let mut i = i1;
    // §6 Loop Justification #7: backward regcpy cluster consumption inside rega::doblk/dopm.
    while i > 0 && regcpy(&old_ins[i - 1]) {
        i -= 1;
        let r = old_ins[i].arg[0]
            .as_tmp()
            .ok_or_else(|| CompileError::Internal {
                pass: "rega",
                message: "regcpy source must be a physical register".into(),
            })?
            .as_u32() as u8;
        move_reg(r, old_ins[i].to, m, ctx)?;
    }
    debug_assert!(m0.n <= m.n);

    let handled_call = if i > 0 && old_ins[i - 1].op == Op::Call {
        let (ret_mask, _) = target.ret_regs(old_ins[i - 1].arg[1]);
        let def = ret_mask | ctx.reg_info.rglob;
        ctx.reg_info
            .rsave
            .iter()
            .copied()
            .filter(|&r| ((1u64 << r) & def) == 0)
            .try_for_each(|r| move_reg(r, Ref::None, m, ctx))?;
        true
    } else {
        false
    };

    emit_pm_transition(m, &m0, ctx.tmps, buf)?;

    old_ins[i..i1]
        .iter()
        .try_for_each(|ip| -> Result<(), CompileError> {
            if let Some(to_tid) = ip.to.as_tmp() {
                m.rfree(to_tid, ctx.reg_info.rglob);
            }
            let r = ip.arg[0]
                .as_tmp()
                .ok_or_else(|| CompileError::Internal {
                    pass: "rega",
                    message: "regcpy source must be a physical register".into(),
                })?
                .as_u32() as u8;
            let r_tid = TmpId(u32::from(r));
            if m.rfind(r_tid).is_none() {
                m.radd(r_tid, r, &ctx.reg_info, &mut ctx.regu)?;
            }
            Ok(())
        })?;

    Ok((i, handled_call))
}

fn dopm_bare_call(
    m: &mut RMap,
    ctx: &mut RegaCtx<'_>,
    buf: &mut InsBuf,
) -> Result<(), CompileError> {
    let m0 = m.clone();
    let def = ctx.reg_info.rglob;
    ctx.reg_info
        .rsave
        .iter()
        .copied()
        .filter(|&r| ((1u64 << r) & def) == 0)
        .try_for_each(|r| move_reg(r, Ref::None, m, ctx))?;
    emit_pm_transition(m, &m0, ctx.tmps, buf)
}

fn doblk<T: TargetSpec>(
    blk: &mut Blk,
    cur: &mut RMap,
    ctx: &mut RegaCtx<'_>,
    target: &T,
) -> Result<(), CompileError> {
    if let Some(tid) = blk.jmp.arg.as_tmp() {
        blk.jmp.arg = ralloc(cur, tid, ctx)?;
    }
    let old_ins = std::mem::take(&mut blk.ins);
    let mut buf = InsBuf::with_capacity(old_ins.len() + 8);
    let mut idx = old_ins.len();
    let mut next_call_handled = false;

    // §6 Loop Justification #7: backward per-block RMap allocation with wait-list recoloring.
    while idx > 0 {
        idx -= 1;
        let ins = old_ins[idx];
        if ins.op == Op::Copy && regcpy(&ins) {
            let before = buf.len();
            let (new_idx, handled) = dopm(&old_ins, idx, cur, ctx, target, &mut buf)?;
            ctx.stmov += (buf.len() - before) as u32;
            idx = new_idx;
            next_call_handled = handled;
            continue;
        }

        if ins.op == Op::Call && !next_call_handled {
            let before = buf.len();
            dopm_bare_call(cur, ctx, &mut buf)?;
            ctx.stmov += (buf.len() - before) as u32;
        }
        next_call_handled = false;

        let ins_idx = buf.emit_idx(ins);
        let mut rf: Option<u8> = None;

        match buf[ins_idx].op {
            Op::Call => {
                let (arg_mask, _) = target.arg_regs(buf[ins_idx].arg[1]);
                let rs = arg_mask | ctx.reg_info.rglob;
                ctx.reg_info
                    .rsave
                    .iter()
                    .copied()
                    .filter(|&r| ((1u64 << r) & rs) == 0)
                    .for_each(|r| {
                        cur.rfree(TmpId(u32::from(r)), ctx.reg_info.rglob);
                    });
            }
            op => {
                if op == Op::Copy
                    && let Some(to_reg) = buf[ins_idx].to.as_tmp().filter(|t| t.as_u32() < TMP0)
                    && let Some(arg0) = buf[ins_idx].arg[0].as_tmp()
                {
                    sethint(arg0, to_reg.as_u32() as u8, ctx.loop_w, ctx.tmps, ctx.visit);
                }
                if buf[ins_idx].to != Ref::None {
                    let to_tid =
                        buf[ins_idx]
                            .to
                            .as_tmp()
                            .ok_or_else(|| CompileError::Internal {
                                pass: "rega",
                                message: format!(
                                    "expected temporary destination, found {:?}",
                                    buf[ins_idx].to
                                ),
                            })?;
                    let is_rglob = to_tid.as_u32() < TMP0
                        && ((1u64 << to_tid.as_u32()) & ctx.reg_info.rglob) != 0;
                    if !is_rglob {
                        rf = cur.rfree(to_tid, ctx.reg_info.rglob);
                        if let Some(r) = rf {
                            buf[ins_idx].to = Ref::Tmp(TmpId(u32::from(r)));
                        } else {
                            if to_tid.as_u32() < TMP0 {
                                return Err(CompileError::Internal {
                                    pass: "rega",
                                    message: format!(
                                        "dead physical register definition R{}",
                                        to_tid.as_u32()
                                    ),
                                });
                            }
                            buf.pop();
                            continue;
                        }
                    }
                }
            }
        }

        let mut ra: Vec<(OperandSlot, TmpId)> = Vec::with_capacity(4);
        let push_prio = |slot: OperandSlot,
                         tid: TmpId,
                         ra: &mut Vec<(OperandSlot, TmpId)>,
                         tmps: &mut IndexVec<TmpId, Tmp>| {
            if hint_reg(tid, tmps).is_some() {
                ra.insert(0, (slot, tid));
            } else {
                ra.push((slot, tid));
            }
        };

        let args = buf[ins_idx].arg;
        (0..2usize).for_each(|x| match args[x] {
            Ref::Mem(mid) => {
                let m = ctx.mems[mid];
                if let Some(bt) = m.base.as_tmp() {
                    push_prio(OperandSlot::MemBase(mid), bt, &mut ra, ctx.tmps);
                }
                if let Some(it) = m.index.as_tmp() {
                    push_prio(OperandSlot::MemIndex(mid), it, &mut ra, ctx.tmps);
                }
            }
            Ref::Tmp(t) => push_prio(OperandSlot::Arg(x), t, &mut ra, ctx.tmps),
            _ => {}
        });

        ra.iter()
            .copied()
            .try_for_each(|(slot, tid)| -> Result<(), CompileError> {
                let allocated = ralloc(cur, tid, ctx)?;
                match slot {
                    OperandSlot::Arg(x) => buf[ins_idx].arg[x] = allocated,
                    OperandSlot::MemBase(mid) => ctx.mems[mid].base = allocated,
                    OperandSlot::MemIndex(mid) => ctx.mems[mid].index = allocated,
                }
                Ok(())
            })?;

        let popped_self_copy =
            buf[ins_idx].op == Op::Copy && buf[ins_idx].to == buf[ins_idx].arg[0];
        if popped_self_copy {
            buf.pop();
        }

        if let Some(rf_reg) = rf
            && let Some(t) = cur.w[usize::from(rf_reg)]
            && !cur.b.contains(usize::from(rf_reg))
            && hint_reg(t, ctx.tmps) == Some(rf_reg)
            && let Some(rt) = cur.rfree(t, ctx.reg_info.rglob)
        {
            ctx.visit[t] = None;
            ralloc(cur, t, ctx)?;
            debug_assert!(cur.b.contains(usize::from(rf_reg)));
            let t_cls = ValCls::try_from(ctx.tmps[t].cls).unwrap_or(ValCls::Kw);
            buf.emit(Ins::new(
                Op::Copy,
                t_cls,
                Ref::Tmp(TmpId(u32::from(rt))),
                Ref::Tmp(TmpId(u32::from(rf_reg))),
                Ref::None,
            ));
            ctx.stmov += 1;
            cur.w[usize::from(rf_reg)] = None;
            let rt_ref = Ref::Tmp(TmpId(u32::from(rt)));
            let rf_ref = Ref::Tmp(TmpId(u32::from(rf_reg)));
            ra.iter().copied().for_each(|(slot, _)| match slot {
                OperandSlot::Arg(x) => {
                    if !popped_self_copy && buf[ins_idx].arg[x] == rt_ref {
                        buf[ins_idx].arg[x] = rf_ref;
                    }
                }
                OperandSlot::MemBase(mid) => {
                    if ctx.mems[mid].base == rt_ref {
                        ctx.mems[mid].base = rf_ref;
                    }
                }
                OperandSlot::MemIndex(mid) => {
                    if ctx.mems[mid].index == rt_ref {
                        ctx.mems[mid].index = rf_ref;
                    }
                }
            });
        }
    }

    blk.ins = buf.finish();
    Ok(())
}

fn mdump(m: &RMap, tmps: &IndexVec<TmpId, Tmp>, out: &mut (impl Write + ?Sized)) -> io::Result<()> {
    (0..m.n)
        .filter(|&i| m.t[i] >= TMP0)
        .try_for_each(|i| write!(out, " ({}, R{})", tmps[TmpId(m.t[i])].name, m.r[i]))?;
    writeln!(out)
}

/// Allocates physical registers, lowers phi/boundary parallel moves, clears all phis, and sets `fn_.reg` (`rega.c:rega`).
pub fn rega<T: TargetSpec>(
    fn_: &mut Fn,
    cfg: &CfgInfo,
    loop_info: &mut LoopInfo,
    mut reg_live: RegLiveInfo,
    target: &T,
    mut dbg: Option<&mut DebugCtx<'_>>,
) -> Result<(), CompileError> {
    let reg_info = target.reg_info();
    let nblks = fn_.blks.len();
    let ntmps = fn_.tmps.len();

    let mut visit: SecondaryMap<TmpId, Option<u8>> = SecondaryMap::with_len(ntmps, None);
    let mut end: SecondaryMap<BlkId, RMap> = SecondaryMap::with_len(nblks, RMap::new(ntmps));
    let mut beg: SecondaryMap<BlkId, RMap> = SecondaryMap::with_len(nblks, RMap::new(ntmps));

    fn_.tmps.iter_mut_enumerated().for_each(|(tid, tmp)| {
        tmp.hint.reg = (tid.as_u32() < TMP0).then_some(tid.as_u32() as u8);
        tmp.hint.weight = i32::MAX;
    });

    let blk_order: Vec<BlkId> = fn_
        .rpo
        .iter()
        .copied()
        .sorted_by(|&a, &b| {
            let wa = loop_info.weight.get(a).copied().unwrap_or(0);
            let wb = loop_info.weight.get(b).copied().unwrap_or(0);
            wb.cmp(&wa)
                .then_with(|| fn_.blks[b].rpo_id.cmp(&fn_.blks[a].rpo_id))
        })
        .collect();

    if !fn_.rpo.is_empty() {
        let start_ins: Vec<Ins> = fn_.blks[fn_.start]
            .ins
            .iter()
            .copied()
            .take_while(regcpy)
            .collect();
        start_ins
            .into_iter()
            .try_for_each(|ins| -> Result<(), CompileError> {
                let to = ins.to.as_tmp().ok_or_else(|| CompileError::Internal {
                    pass: "rega",
                    message: "start regcpy must define a temporary".into(),
                })?;
                let r = ins.arg[0]
                    .as_tmp()
                    .ok_or_else(|| CompileError::Internal {
                        pass: "rega",
                        message: "start regcpy source must be a physical register".into(),
                    })?
                    .as_u32() as u8;
                sethint(to, r, i32::MAX, &mut fn_.tmps, &mut visit);
                Ok(())
            })?;
    }

    let mut stmov: u32;
    let regu: u64;
    {
        let mut ctx = RegaCtx {
            tmps: &mut fn_.tmps,
            mems: &mut fn_.mems,
            visit: &mut visit,
            reg_info,
            regu: 0,
            loop_w: i32::MAX,
            stmov: 0,
        };
        let mut cur = RMap::new(ntmps);
        blk_order
            .into_iter()
            .try_for_each(|bid| -> Result<(), CompileError> {
                ctx.loop_w = loop_info.weight.get(bid).copied().unwrap_or(0);
                cur.reset();

                let rl: Vec<(TmpId, bool, bool, u32)> = reg_live.out_[bid]
                    .iter_ones()
                    .filter(|&t| t >= TMP0 as usize)
                    .map(|t| {
                        let tid = TmpId::from_index(t);
                        let has_visit = ctx.visit[tid].is_some();
                        let has_hint = hint_reg(tid, ctx.tmps).is_some();
                        let cost = ctx.tmps[tid].cost;
                        (tid, has_visit, has_hint, cost)
                    })
                    .sorted_by(|a, b| {
                        b.1.cmp(&a.1)
                            .then_with(|| b.2.cmp(&a.2))
                            .then_with(|| b.3.cmp(&a.3))
                    })
                    .collect();

                reg_live.out_[bid]
                    .iter_ones()
                    .take_while(|&r| r < TMP0 as usize)
                    .try_for_each(|r| {
                        cur.radd(TmpId::from_index(r), r as u8, &ctx.reg_info, &mut ctx.regu)
                    })?;

                rl.iter().try_for_each(|&(tid, _, _, _)| {
                    ralloctry(&mut cur, tid, true, &mut ctx).map(|_| ())
                })?;
                rl.iter()
                    .try_for_each(|&(tid, _, _, _)| ralloc(&mut cur, tid, &mut ctx).map(|_| ()))?;

                end[bid] = cur.clone();
                doblk(&mut fn_.blks[bid], &mut cur, &mut ctx, target)?;

                // Mutate `reg_live.in_` in place to feed Step 4 (`rega.c:548-551,662`).
                reg_live.in_[bid].copy_from(&cur.b);
                fn_.blks[bid]
                    .phis
                    .iter()
                    .filter(|phi| !phi.is_dead())
                    .for_each(|phi| {
                        if let Some(t) = phi.to.as_tmp() {
                            reg_live.in_[bid].clear(t.index());
                        }
                    });
                beg[bid] = cur.clone();
                Ok(())
            })?;
        stmov = ctx.stmov;
        regu = ctx.regu;
    }

    let rpo_snap = fn_.rpo.clone();
    rpo_snap
        .iter()
        .copied()
        .filter(|&s| cfg.preds[s].len() > 1)
        .try_for_each(|s| -> Result<(), CompileError> {
            let mut rl = [SharedReg::Unseen; TMP0 as usize];

            fn_.blks[s]
                .phis
                .iter()
                .filter(|phi| !phi.is_dead())
                .for_each(|phi| {
                    let Some(to_tid) = phi.to.as_tmp() else {
                        return;
                    };
                    let Some(r) = beg[s].rfind(to_tid) else {
                        return;
                    };
                    let r_idx = usize::from(r);
                    phi.args.iter().for_each(|&(pred, src)| {
                        let Some(src_tid) = src.as_tmp() else {
                            return;
                        };
                        let Some(x) = end[pred].rfind(src_tid) else {
                            return;
                        };
                        rl[r_idx] = match rl[r_idx] {
                            SharedReg::Unseen => SharedReg::Single(x),
                            SharedReg::Single(prev) if prev == x => SharedReg::Single(x),
                            _ => SharedReg::Conflict,
                        };
                    });
                    if rl[r_idx] == SharedReg::Unseen {
                        rl[r_idx] = SharedReg::Conflict;
                    }
                });

            let m = &mut beg[s];
            (0..m.n).for_each(|j| {
                let t = TmpId(m.t[j]);
                let r_idx = usize::from(m.r[j]);
                if rl[r_idx] != SharedReg::Unseen || t.as_u32() < TMP0 {
                    return;
                }
                cfg.preds[s].iter().copied().for_each(|pred| {
                    let Some(x) = end[pred].rfind(t) else {
                        return;
                    };
                    rl[r_idx] = match rl[r_idx] {
                        SharedReg::Unseen => SharedReg::Single(x),
                        SharedReg::Single(prev) if prev == x => SharedReg::Single(x),
                        _ => SharedReg::Conflict,
                    };
                });
                if rl[r_idx] == SharedReg::Unseen {
                    rl[r_idx] = SharedReg::Conflict;
                }
            });

            let mut pm: Vec<Pmove> = Vec::new();
            (0..m.n).for_each(|j| {
                let t = TmpId(m.t[j]);
                let r = m.r[j];
                let r_idx = usize::from(r);
                debug_assert!(rl[r_idx] != SharedReg::Unseen || t.as_u32() < TMP0);
                if let SharedReg::Single(x) = rl[r_idx]
                    && !m.b.contains(usize::from(x))
                {
                    let cls = ValCls::try_from(fn_.tmps[t].cls).unwrap_or(ValCls::Kw);
                    pm.push(Pmove {
                        src: Ref::Tmp(TmpId(u32::from(x))),
                        dst: Ref::Tmp(TmpId(u32::from(r))),
                        cls,
                    });
                    m.r[j] = x;
                    m.b.set(usize::from(x));
                }
            });

            let mut buf = InsBuf::with_capacity(pm.len());
            pmgen(&pm, &mut buf)?;
            if !buf.is_empty() {
                let mut prepended = buf.finish();
                stmov += prepended.len() as u32;
                prepended.append(&mut fn_.blks[s].ins);
                fn_.blks[s].ins = prepended;
            }
            Ok(())
        })?;

    if let Some(ctx_dbg) = dbg.as_deref_mut()
        && ctx_dbg.is_enabled(DebugFlags::R)
    {
        let _ = writeln!(ctx_dbg.out, "\n> Register mappings:");
        rpo_snap.iter().copied().for_each(|bid| {
            let _ = write!(ctx_dbg.out, "\t{:<10} beg", fn_.blks[bid].name);
            let _ = mdump(&beg[bid], &fn_.tmps, ctx_dbg.out);
            let _ = write!(ctx_dbg.out, "\t           end");
            let _ = mdump(&end[bid], &fn_.tmps, ctx_dbg.out);
        });
        let _ = writeln!(ctx_dbg.out);
    }

    let mut stblk: u32 = 0;
    rpo_snap
        .iter()
        .copied()
        .try_for_each(|b| -> Result<(), CompileError> {
            [0usize, 1usize]
                .into_iter()
                .try_for_each(|edge_idx| -> Result<(), CompileError> {
                    let succ = if edge_idx == 0 {
                        fn_.blks[b].s1
                    } else {
                        fn_.blks[b].s2
                    };
                    let Some(s) = succ else {
                        return Ok(());
                    };

                    let mut pm: Vec<Pmove> = Vec::new();
                    fn_.blks[s]
                        .phis
                        .iter()
                        .filter(|phi| !phi.is_dead())
                        .try_for_each(|phi| -> Result<(), CompileError> {
                            let dst = match phi.to {
                                Ref::Slot(sl) => Ref::Slot(sl),
                                Ref::Tmp(tid) => match beg[s].rfind(tid) {
                                    Some(r) => Ref::Tmp(TmpId(u32::from(r))),
                                    None => return Ok(()),
                                },
                                other => {
                                    return Err(CompileError::Internal {
                                        pass: "rega",
                                        message: format!("unexpected phi destination {other:?}"),
                                    });
                                }
                            };
                            let raw_src = phi.arg_for(b).ok_or_else(|| CompileError::Internal {
                                pass: "rega",
                                message: format!(
                                    "missing phi arg for @{} in @{}",
                                    fn_.blks[b].name, fn_.blks[s].name
                                ),
                            })?;
                            let src = match raw_src.as_tmp() {
                                Some(t) => end[b].rref(t, &fn_.tmps)?,
                                None => raw_src,
                            };
                            pm.push(Pmove {
                                src,
                                dst,
                                cls: phi.cls,
                            });
                            Ok(())
                        })?;

                    reg_live.in_[s]
                        .iter_ones()
                        .filter(|&t| t >= TMP0 as usize)
                        .try_for_each(|t_idx| -> Result<(), CompileError> {
                            let tid = TmpId::from_index(t_idx);
                            let src = end[b].rref(tid, &fn_.tmps)?;
                            let dst = beg[s].rref(tid, &fn_.tmps)?;
                            let cls = ValCls::try_from(fn_.tmps[tid].cls).unwrap_or(ValCls::Kw);
                            pm.push(Pmove { src, dst, cls });
                            Ok(())
                        })?;

                    let mut buf = InsBuf::with_capacity(pm.len());
                    pmgen(&pm, &mut buf)?;
                    if buf.is_empty() {
                        return Ok(());
                    }

                    let ins_vec = buf.finish();
                    stmov += ins_vec.len() as u32;
                    stblk += 1;
                    let mut b1 = Blk::new(format!("{}_{}", fn_.blks[b].name, fn_.blks[s].name));
                    b1.ins = ins_vec;
                    b1.jmp = Jmp::new(JmpKind::Jmp, Ref::None);
                    b1.s1 = Some(s);
                    let b1_id = fn_.blks.push(b1);

                    let wb = loop_info.weight.get(b).copied().unwrap_or(0);
                    let ws = loop_info.weight.get(s).copied().unwrap_or(0);
                    loop_info
                        .weight
                        .set(b1_id, ((i64::from(wb) + i64::from(ws)) / 2) as i32);

                    if edge_idx == 0 {
                        fn_.blks[b].s1 = Some(b1_id);
                    } else {
                        fn_.blks[b].s2 = Some(b1_id);
                    }
                    fn_.blks[b1_id].rpo_id = Some(fn_.rpo.len() as u32);
                    fn_.rpo.push(b1_id);
                    Ok(())
                })
        })?;

    fn_.blks.iter_mut().for_each(|blk| blk.phis.clear());
    fn_.reg = regu;

    if let Some(ctx_dbg) = dbg
        && ctx_dbg.is_enabled(DebugFlags::R)
    {
        let _ = writeln!(ctx_dbg.out, "\n> Register allocation statistics:");
        let _ = writeln!(ctx_dbg.out, "\tnew moves:  {stmov}");
        let _ = writeln!(ctx_dbg.out, "\tnew blocks: {stblk}");
        let _ = writeln!(ctx_dbg.out, "\n> After register allocation:");
        let _ = print_fn(fn_, ctx_dbg.interner, ctx_dbg.out);
    }

    Ok(())
}
