//! Per-function optimization, ABI lowering, instruction selection, and register allocation pipeline.

use qbe_ir::{CfgInfo, CompileError, DebugSink, EmitContext, Fn, IndexVec, RegInfo, Typ, TypId};
use qbe_opt::{
    coalesce, fillalias, fillcfg, fillcost, filldom, filllive, fillloop, filluse, gcm, gvn,
    ifconvert, loadopt, promote, rega, simpl, simplcfg, simpljmp, spill, ssa, ssacheck,
};
use qbe_target::TargetBackend;

use crate::debug::{emit_debug_epilogue, emit_parse_debug, with_debug_ctx};

/// Populates hardware register temporary classes (`0..TMP0`) for `reg_info`.
#[inline]
pub fn bind_target_regs(fn_: &mut Fn, reg_info: RegInfo) {
    fn_.bind_target_regs(reg_info);
}

/// Executes the canonical per-function compilation pipeline for `target` and returns the final CFG.
pub fn run_function_pipeline<T: TargetBackend>(
    fn_: &mut Fn,
    types: &IndexVec<TypId, Typ>,
    target: &T,
    emit_ctx: &mut EmitContext,
    mut dbg: Option<&mut DebugSink<'_>>,
) -> Result<CfgInfo, CompileError> {
    bind_target_regs(fn_, target.reg_info());
    if fn_.blks.get(fn_.start).is_none() {
        return Err(CompileError::Internal {
            pass: "pipeline",
            message: format!(
                "function '{}' start block {:?} is missing (blks len {})",
                fn_.name,
                fn_.start,
                fn_.blks.len()
            ),
        });
    }
    emit_parse_debug(fn_, &emit_ctx.interner, dbg.as_deref_mut())?;

    with_debug_ctx(dbg.as_deref_mut(), &emit_ctx.interner, |ctx| {
        target.abi0(fn_, ctx)
    })?;
    let cfg = fillcfg(fn_, None);
    let uses = filluse(fn_, &cfg);
    with_debug_ctx(dbg.as_deref_mut(), &emit_ctx.interner, |ctx| {
        promote(fn_, &cfg, &uses, ctx)
    })?;
    let uses = filluse(fn_, &cfg);
    let dom = with_debug_ctx(dbg.as_deref_mut(), &emit_ctx.interner, |ctx| {
        ssa(fn_, &cfg, &uses, target, ctx)
    })?;
    let uses = filluse(fn_, &cfg);
    ssacheck(fn_, &cfg, &dom, &uses)?;
    let alias = fillalias(fn_, &cfg);
    with_debug_ctx(dbg.as_deref_mut(), &emit_ctx.interner, |ctx| {
        loadopt(fn_, &cfg, &dom, &alias, ctx);
    });
    let uses = filluse(fn_, &cfg);
    let alias = fillalias(fn_, &cfg);
    with_debug_ctx(dbg.as_deref_mut(), &emit_ctx.interner, |ctx| {
        coalesce(fn_, &cfg, &uses, &alias, ctx);
    });
    let mut uses = filluse(fn_, &cfg);
    let dom = filldom(fn_, &cfg);
    ssacheck(fn_, &cfg, &dom, &uses)?;
    with_debug_ctx(dbg.as_deref_mut(), &emit_ctx.interner, |ctx| {
        gvn(fn_, &cfg, &dom, &mut uses, ctx)
    })?;
    let mut cfg = fillcfg(fn_, None);
    with_debug_ctx(dbg.as_deref_mut(), &emit_ctx.interner, |ctx| {
        simplcfg(fn_, &mut cfg, ctx);
    });
    let mut uses = filluse(fn_, &cfg);
    let dom = filldom(fn_, &cfg);
    with_debug_ctx(dbg.as_deref_mut(), &emit_ctx.interner, |ctx| {
        gcm(fn_, &cfg, &dom, &mut uses, ctx);
    });
    let uses = filluse(fn_, &cfg);
    ssacheck(fn_, &cfg, &dom, &uses)?;

    // Speculative select conversion runs only on targets supporting conditional select.
    if target.can_sel() {
        with_debug_ctx(dbg.as_deref_mut(), &emit_ctx.interner, |ctx| {
            ifconvert(fn_, &mut cfg, ctx);
        });
        cfg = fillcfg(fn_, None);
        let uses = filluse(fn_, &cfg);
        let dom = filldom(fn_, &cfg);
        ssacheck(fn_, &cfg, &dom, &uses)?;
    }

    with_debug_ctx(dbg.as_deref_mut(), &emit_ctx.interner, |ctx| {
        target.abi1(fn_, types, None, ctx)
    })?;
    simpl(fn_);
    let cfg = fillcfg(fn_, None);
    let mut uses = filluse(fn_, &cfg);
    // `isel` takes `DebugSink` directly so it may mutate `emit_ctx.interner` without borrow aliasing.
    target.isel(fn_, &mut uses, emit_ctx, dbg.as_deref_mut())?;
    let cfg = fillcfg(fn_, None);
    let mut live = with_debug_ctx(dbg.as_deref_mut(), &emit_ctx.interner, |ctx| {
        filllive(fn_, &cfg, target, ctx)
    });
    let mut loop_info = fillloop(fn_, &cfg);
    with_debug_ctx(dbg.as_deref_mut(), &emit_ctx.interner, |ctx| {
        fillcost(fn_, &cfg, &loop_info, &mut live, ctx);
    });
    let reg_live = with_debug_ctx(dbg.as_deref_mut(), &emit_ctx.interner, |ctx| {
        spill(fn_, &cfg, live, &loop_info, target, ctx)
    })?;
    with_debug_ctx(dbg.as_deref_mut(), &emit_ctx.interner, |ctx| {
        rega(fn_, &cfg, &mut loop_info, reg_live, target, ctx)
    })?;
    let cfg = fillcfg(fn_, Some(&loop_info));
    simpljmp(fn_, &cfg, &mut loop_info);
    let cfg = fillcfg(fn_, Some(&loop_info));

    if fn_.rpo.first() != Some(&fn_.start) {
        return Err(CompileError::Internal {
            pass: "pipeline",
            message: format!(
                "function '{}' RPO entry {:?} does not match start block {:?}",
                fn_.name,
                fn_.rpo.first(),
                fn_.start
            ),
        });
    }

    emit_debug_epilogue(dbg)?;
    Ok(cfg)
}
