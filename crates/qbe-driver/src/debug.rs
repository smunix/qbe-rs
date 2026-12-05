//! Debug flag parsing delegation and short-lived `DebugCtx` borrow-splitting helpers.

use qbe_ir::{CompileError, DebugCtx, DebugFlags, DebugSink, Fn, StringInterner, print_fn};

/// Parses `-d` debug dump selectors by delegating to `qbe_ir::DebugFlags::parse`.
#[inline]
pub fn parse_debug_flags(spec: &str) -> DebugFlags {
    DebugFlags::parse(spec)
}

/// Runs a pass with a short-lived `DebugCtx` borrowing `interner` only for the duration of `f`.
///
/// Keeping the `interner` borrow scoped per pass lets `TargetBackend::isel` take `&mut EmitContext`
/// alongside `Option<&mut DebugSink<'_>>` without aliasing `emit_ctx.interner`.
#[inline]
pub fn with_debug_ctx<R>(
    sink: Option<&mut DebugSink<'_>>,
    interner: &StringInterner,
    f: impl FnOnce(Option<&mut DebugCtx<'_>>) -> R,
) -> R {
    match sink {
        Some(s) => {
            let mut ctx = DebugCtx {
                flags: s.flags,
                interner,
                out: &mut *s.out,
            };
            f(Some(&mut ctx))
        }
        None => f(None),
    }
}

/// Emits the function debug header and optional post-parse IR dump (`-dP`).
pub fn emit_parse_debug(
    fn_: &Fn,
    interner: &StringInterner,
    sink: Option<&mut DebugSink<'_>>,
) -> Result<(), CompileError> {
    let Some(s) = sink else {
        return Ok(());
    };
    write!(s.out, "**** Function {} ****", fn_.name)?;
    if s.is_enabled(DebugFlags::P) {
        writeln!(s.out, "\n> After parsing:")?;
        print_fn(fn_, interner, s.out)?;
    }
    Ok(())
}

/// Emits the trailing newline closing a function's debug output block.
pub fn emit_debug_epilogue(sink: Option<&mut DebugSink<'_>>) -> Result<(), CompileError> {
    if let Some(s) = sink {
        writeln!(s.out)?;
    }
    Ok(())
}
