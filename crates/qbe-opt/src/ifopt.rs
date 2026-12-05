//! Speculative if-conversion of small pure `jnz` diamonds into `Osel0`/`Osel1` chains (`ifopt.c`).

use qbe_ir::{
    Blk, BlkId, CfgInfo, DebugCtx, DebugFlags, Fn, Ins, Jmp, JmpKind, Op, Phi, Ref, ValCls,
    print_fn,
};

use crate::cfg::ifgraph;
use crate::gcm::pinned;

const MAX_INS: usize = 2;
const MAX_PHIS: usize = 2;

fn ok_branch(blk: &Blk) -> bool {
    blk.ins
        .iter()
        .filter(|ins| ins.op != Op::Dbgloc)
        .try_fold(0usize, |count, ins| {
            if pinned(ins) {
                return Err(());
            }
            let next = count + usize::from(ins.op != Op::Nop);
            if next <= MAX_INS { Ok(next) } else { Err(()) }
        })
        .is_ok()
}

fn ok_join(blk: &Blk) -> bool {
    blk.phis
        .iter()
        .filter(|p| !p.is_dead())
        .try_fold(0usize, |count, p| {
            if p.cls.kbase() != 0 {
                return Err(());
            }
            let next = count + 1;
            if next <= MAX_PHIS { Ok(next) } else { Err(()) }
        })
        .is_ok()
}

fn ok_graph(fn_: &Fn, cfg: &CfgInfo, ifb: BlkId, thenb: BlkId, elseb: BlkId, joinb: BlkId) -> bool {
    if cfg.preds[joinb].len() != 2 || !ok_join(&fn_.blks[joinb]) {
        return false;
    }
    debug_assert_ne!(thenb, elseb);
    if thenb != ifb && !ok_branch(&fn_.blks[thenb]) {
        return false;
    }
    if elseb != ifb && !ok_branch(&fn_.blks[elseb]) {
        return false;
    }
    true
}

fn convert(fn_: &mut Fn, cfg: &mut CfgInfo, ifb: BlkId, thenb: BlkId, elseb: BlkId, joinb: BlkId) {
    let mut ins: Vec<Ins> = fn_.blks[ifb]
        .ins
        .iter()
        .copied()
        .filter(|i| i.op != Op::Nop)
        .collect();
    if thenb != ifb {
        ins.extend(
            fn_.blks[thenb]
                .ins
                .iter()
                .copied()
                .filter(|i| i.op != Op::Nop),
        );
    }
    if elseb != ifb {
        ins.extend(
            fn_.blks[elseb]
                .ins
                .iter()
                .copied()
                .filter(|i| i.op != Op::Nop),
        );
    }

    debug_assert_eq!(cfg.preds[joinb].len(), 2);
    let cond = fn_.blks[ifb].jmp.arg;
    let phis: Vec<Phi> = std::mem::take(&mut fn_.blks[joinb].phis)
        .into_iter()
        .filter(|p| !p.is_dead())
        .collect();

    if !phis.is_empty() {
        ins.push(Ins::new(Op::Sel0, ValCls::Kw, Ref::None, cond, Ref::None));
        phis.into_iter().for_each(|p| {
            let a_then = p
                .arg_for(thenb)
                .expect("join phi must contain then-branch edge");
            let a_else = p
                .arg_for(elseb)
                .expect("join phi must contain else-branch edge");
            ins.push(Ins::new(Op::Sel1, p.cls, p.to, a_then, a_else));
        });
    }

    fn_.blks[ifb].ins = ins;
    fn_.blks[ifb].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
    fn_.blks[ifb].s1 = Some(joinb);
    fn_.blks[ifb].s2 = None;
    cfg.preds[joinb] = vec![ifb];
}

/// Converts eligible pure `jnz` diamonds into `Osel0`/`Osel1` sequences (`ifopt.c:ifconvert`).
pub fn ifconvert(fn_: &mut Fn, cfg: &mut CfgInfo, mut dbg: Option<&mut DebugCtx<'_>>) {
    if let Some(ctx) = dbg.as_deref_mut()
        && ctx.is_enabled(DebugFlags::K)
    {
        let _ = writeln!(ctx.out, "\n> If-conversion:");
    }

    let rpo_snap = fn_.rpo.clone();
    rpo_snap.into_iter().for_each(|ifb| {
        if let Some((thenb, elseb, joinb)) = ifgraph(ifb, fn_, cfg)
            && ok_graph(fn_, cfg, ifb, thenb, elseb, joinb)
        {
            if let Some(ctx) = dbg.as_deref_mut()
                && ctx.is_enabled(DebugFlags::K)
            {
                let _ = writeln!(
                    ctx.out,
                    "    @{} -> @{}, @{} -> @{}",
                    fn_.blks[ifb].name,
                    fn_.blks[thenb].name,
                    fn_.blks[elseb].name,
                    fn_.blks[joinb].name,
                );
            }
            convert(fn_, cfg, ifb, thenb, elseb, joinb);
        }
    });

    if let Some(ctx) = dbg
        && ctx.is_enabled(DebugFlags::K)
    {
        let _ = writeln!(ctx.out, "\n> After if-conversion:");
        let _ = print_fn(fn_, ctx.interner, ctx.out);
    }
}
