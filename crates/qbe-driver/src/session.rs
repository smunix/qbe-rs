//! Stateful multi-file compilation session and single-source convenience entry point.

use std::fmt;
use std::io::{self, Write};

use itertools::Itertools;
use qbe_ir::{CompileError, DebugFlags, DebugSink, EmitContext, Module, ModuleItem, TargetKind};
use qbe_target::{Target, TargetBackend};

use crate::pipeline::run_function_pipeline;

/// Configuration options controlling compilation debug dumps.
#[derive(Default)]
pub struct CompileOptions {
    pub debug_flags: DebugFlags,
    pub debug_writer: Option<Box<dyn Write + Send>>,
}

impl fmt::Debug for CompileOptions {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CompileOptions")
            .field("debug_flags", &self.debug_flags)
            .field("has_debug_writer", &self.debug_writer.is_some())
            .finish()
    }
}

/// Lifecycle state of a `CompileSession`.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub enum SessionState {
    Initialized,
    UnitReady,
    Failed,
    Finished,
}

/// Stateful multi-file compilation driver sharing one `EmitContext` across translation units.
pub struct CompileSession {
    target: TargetKind,
    opts: CompileOptions,
    emit_ctx: EmitContext,
    state: SessionState,
}

impl fmt::Debug for CompileSession {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CompileSession")
            .field("target", &self.target)
            .field("opts", &self.opts)
            .field("state", &self.state)
            .finish()
    }
}

impl CompileSession {
    /// Creates a new compilation session targeting `target`.
    pub fn new(target: TargetKind, opts: CompileOptions) -> Self {
        Self {
            target,
            opts,
            emit_ctx: EmitContext::new(target),
            state: SessionState::Initialized,
        }
    }

    /// Returns the current session lifecycle state.
    #[inline]
    pub const fn state(&self) -> SessionState {
        self.state
    }

    /// Returns the configured target kind.
    #[inline]
    pub const fn target(&self) -> TargetKind {
        self.target
    }

    /// Returns an immutable view of the shared emission context.
    #[inline]
    pub const fn emit_ctx(&self) -> &EmitContext {
        &self.emit_ctx
    }

    fn guard_active(&self, action: &str) -> Result<(), CompileError> {
        match self.state {
            SessionState::Initialized | SessionState::UnitReady => Ok(()),
            SessionState::Failed => Err(CompileError::InvalidInput {
                context: "CompileSession".into(),
                message: format!("session is in Failed state; cannot {action}"),
            }),
            SessionState::Finished => Err(CompileError::InvalidInput {
                context: "CompileSession".into(),
                message: format!("session is in Finished state; cannot {action}"),
            }),
        }
    }

    /// Parses one translation unit using the session's shared `StringInterner` and fresh file-scoped `Module.types`.
    pub fn parse_unit(&mut self, src: &str, filename: &str) -> Result<Module, CompileError> {
        self.guard_active("parse further units")?;
        match qbe_parse::parse_module(src, filename, &mut self.emit_ctx.interner) {
            Ok(module) => Ok(module),
            Err(err) => {
                self.state = SessionState::Failed;
                Err(err)
            }
        }
    }

    /// Compiles one ordered `Module`, emitting `dbgfile`, `data`, and functions into `out` unless `-d` suppresses assembly.
    pub fn compile_unit(
        &mut self,
        module: Module,
        out: &mut dyn Write,
    ) -> Result<(), CompileError> {
        self.guard_active("compile further units")?;
        let target = Target::from(self.target);
        let suppress_asm = self.opts.debug_flags.any();
        let types = module.types;

        let result = module
            .items
            .into_iter()
            .try_for_each(|item| -> Result<(), CompileError> {
                match item {
                    ModuleItem::DbgFile(path) => {
                        if !suppress_asm {
                            self.emit_ctx.emit_dbg_file(&path, out)?;
                        }
                        Ok(())
                    }
                    ModuleItem::Data(dat) => {
                        if !suppress_asm {
                            self.emit_ctx.emit_dat(&dat, out)?;
                            writeln!(out, "/* end data */\n")?;
                        }
                        Ok(())
                    }
                    ModuleItem::Func(mut fn_) => {
                        let cfg = if suppress_asm {
                            let flags = self.opts.debug_flags;
                            match self.opts.debug_writer.as_deref_mut() {
                                Some(writer) => {
                                    let mut sink = DebugSink { flags, out: writer };
                                    run_function_pipeline(
                                        &mut fn_,
                                        &types,
                                        &target,
                                        &mut self.emit_ctx,
                                        Some(&mut sink),
                                    )?
                                }
                                None => {
                                    let mut stderr = io::stderr().lock();
                                    let mut sink = DebugSink {
                                        flags,
                                        out: &mut stderr,
                                    };
                                    run_function_pipeline(
                                        &mut fn_,
                                        &types,
                                        &target,
                                        &mut self.emit_ctx,
                                        Some(&mut sink),
                                    )?
                                }
                            }
                        } else {
                            run_function_pipeline(
                                &mut fn_,
                                &types,
                                &target,
                                &mut self.emit_ctx,
                                None,
                            )?
                        };

                        if !suppress_asm {
                            target.emit_fn(&fn_, &cfg, &mut self.emit_ctx, out)?;
                            writeln!(out, "/* end function {} */\n", fn_.name)?;
                        }
                        Ok(())
                    }
                }
            });

        match result {
            Ok(()) => {
                self.state = SessionState::UnitReady;
                Ok(())
            }
            Err(err) => {
                self.state = SessionState::Failed;
                Err(err)
            }
        }
    }

    /// Consumes the session and emits the single pooled constant table and target epilogue unless `-d` suppresses assembly.
    pub fn finish(mut self, out: &mut dyn Write) -> Result<(), CompileError> {
        self.guard_active("finish")?;
        if !self.opts.debug_flags.any() {
            let target = Target::from(self.target);
            if let Err(err) = target.emit_fin(&mut self.emit_ctx, out) {
                self.state = SessionState::Failed;
                return Err(err);
            }
        }
        self.state = SessionState::Finished;
        Ok(())
    }
}

/// Compiles a single QBE IL source string to target assembly in one session.
pub fn compile_source(
    src: &str,
    filename: &str,
    target: TargetKind,
    opts: CompileOptions,
    out: &mut dyn Write,
) -> Result<(), CompileError> {
    let mut session = CompileSession::new(target, opts);
    let module = session.parse_unit(src, filename)?;
    session.compile_unit(module, out)?;
    session.finish(out)
}

/// Formats the comma-separated target list marking `default_target` with `(default)`.
pub fn format_target_list(default_target: TargetKind) -> String {
    TargetKind::ALL
        .iter()
        .map(|&kind| {
            if kind == default_target {
                format!("{} (default)", kind.name())
            } else {
                kind.name().to_string()
            }
        })
        .join(", ")
}
