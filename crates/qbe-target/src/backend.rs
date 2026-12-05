//! Target backend trait and static `TargetKind` dispatch.

use std::io::Write;

use qbe_ir::{
    CfgInfo, CompileError, DebugCtx, DebugSink, EmitContext, Fn, IndexVec, LoopInfo, Op, Ref,
    RegInfo, TargetKind, TargetSpec, Typ, TypId, UseInfo,
};

use crate::amd64::{Amd64Apple, Amd64Sysv, Amd64Win};
use crate::arm64::{Arm64Apple, Arm64Elf};
use crate::rv64::Rv64Elf;

/// Target lowering, instruction selection, and GAS emission contract.
pub trait TargetBackend: TargetSpec {
    fn abi0(&self, fn_: &mut Fn, dbg: Option<&mut DebugCtx<'_>>) -> Result<(), CompileError>;

    fn abi1(
        &self,
        fn_: &mut Fn,
        types: &IndexVec<TypId, Typ>,
        loop_info: Option<&mut LoopInfo>,
        dbg: Option<&mut DebugCtx<'_>>,
    ) -> Result<(), CompileError>;

    fn isel(
        &self,
        fn_: &mut Fn,
        use_info: &mut UseInfo,
        emit_ctx: &mut EmitContext,
        dbg: Option<&mut DebugSink<'_>>,
    ) -> Result<(), CompileError>;

    fn emit_fn(
        &self,
        fn_: &Fn,
        cfg: &CfgInfo,
        emit_ctx: &mut EmitContext,
        out: &mut dyn Write,
    ) -> Result<(), CompileError>;

    fn emit_fin(&self, emit_ctx: &mut EmitContext, out: &mut dyn Write)
    -> Result<(), CompileError>;
}

/// Static dispatch wrapper over concrete zero-sized target backends.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub enum Target {
    Amd64Sysv(Amd64Sysv),
    Amd64Apple(Amd64Apple),
    Amd64Win(Amd64Win),
    Arm64(Arm64Elf),
    Arm64Apple(Arm64Apple),
    Rv64(Rv64Elf),
}

impl From<TargetKind> for Target {
    #[inline]
    fn from(kind: TargetKind) -> Self {
        match kind {
            TargetKind::Amd64Sysv => Self::Amd64Sysv(Amd64Sysv),
            TargetKind::Amd64Apple => Self::Amd64Apple(Amd64Apple),
            TargetKind::Amd64Win => Self::Amd64Win(Amd64Win),
            TargetKind::Arm64 => Self::Arm64(Arm64Elf),
            TargetKind::Arm64Apple => Self::Arm64Apple(Arm64Apple),
            TargetKind::Rv64 => Self::Rv64(Rv64Elf),
        }
    }
}

impl Target {
    pub fn from_kind(kind: TargetKind) -> Result<Self, CompileError> {
        Ok(Self::from(kind))
    }
}

impl TargetSpec for Target {
    fn kind(&self) -> TargetKind {
        match self {
            Self::Amd64Sysv(t) => t.kind(),
            Self::Amd64Apple(t) => t.kind(),
            Self::Amd64Win(t) => t.kind(),
            Self::Arm64(t) => t.kind(),
            Self::Arm64Apple(t) => t.kind(),
            Self::Rv64(t) => t.kind(),
        }
    }

    fn name(&self) -> &'static str {
        match self {
            Self::Amd64Sysv(t) => t.name(),
            Self::Amd64Apple(t) => t.name(),
            Self::Amd64Win(t) => t.name(),
            Self::Arm64(t) => t.name(),
            Self::Arm64Apple(t) => t.name(),
            Self::Rv64(t) => t.name(),
        }
    }

    fn reg_info(&self) -> RegInfo {
        match self {
            Self::Amd64Sysv(t) => t.reg_info(),
            Self::Amd64Apple(t) => t.reg_info(),
            Self::Amd64Win(t) => t.reg_info(),
            Self::Arm64(t) => t.reg_info(),
            Self::Arm64Apple(t) => t.reg_info(),
            Self::Rv64(t) => t.reg_info(),
        }
    }

    fn ret_regs(&self, call_ref: Ref) -> (u64, [u8; 2]) {
        match self {
            Self::Amd64Sysv(t) => t.ret_regs(call_ref),
            Self::Amd64Apple(t) => t.ret_regs(call_ref),
            Self::Amd64Win(t) => t.ret_regs(call_ref),
            Self::Arm64(t) => t.ret_regs(call_ref),
            Self::Arm64Apple(t) => t.ret_regs(call_ref),
            Self::Rv64(t) => t.ret_regs(call_ref),
        }
    }

    fn arg_regs(&self, call_ref: Ref) -> (u64, [u8; 2]) {
        match self {
            Self::Amd64Sysv(t) => t.arg_regs(call_ref),
            Self::Amd64Apple(t) => t.arg_regs(call_ref),
            Self::Amd64Win(t) => t.arg_regs(call_ref),
            Self::Arm64(t) => t.arg_regs(call_ref),
            Self::Arm64Apple(t) => t.arg_regs(call_ref),
            Self::Rv64(t) => t.arg_regs(call_ref),
        }
    }

    fn mem_args(&self, op: Op) -> u8 {
        match self {
            Self::Amd64Sysv(t) => t.mem_args(op),
            Self::Amd64Apple(t) => t.mem_args(op),
            Self::Amd64Win(t) => t.mem_args(op),
            Self::Arm64(t) => t.mem_args(op),
            Self::Arm64Apple(t) => t.mem_args(op),
            Self::Rv64(t) => t.mem_args(op),
        }
    }

    fn can_sel(&self) -> bool {
        match self {
            Self::Amd64Sysv(t) => t.can_sel(),
            Self::Amd64Apple(t) => t.can_sel(),
            Self::Amd64Win(t) => t.can_sel(),
            Self::Arm64(t) => t.can_sel(),
            Self::Arm64Apple(t) => t.can_sel(),
            Self::Rv64(t) => t.can_sel(),
        }
    }

    fn is_apple(&self) -> bool {
        match self {
            Self::Amd64Sysv(t) => t.is_apple(),
            Self::Amd64Apple(t) => t.is_apple(),
            Self::Amd64Win(t) => t.is_apple(),
            Self::Arm64(t) => t.is_apple(),
            Self::Arm64Apple(t) => t.is_apple(),
            Self::Rv64(t) => t.is_apple(),
        }
    }

    fn is_windows(&self) -> bool {
        match self {
            Self::Amd64Sysv(t) => t.is_windows(),
            Self::Amd64Apple(t) => t.is_windows(),
            Self::Amd64Win(t) => t.is_windows(),
            Self::Arm64(t) => t.is_windows(),
            Self::Arm64Apple(t) => t.is_windows(),
            Self::Rv64(t) => t.is_windows(),
        }
    }

    fn as_loc(&self) -> &'static str {
        match self {
            Self::Amd64Sysv(t) => t.as_loc(),
            Self::Amd64Apple(t) => t.as_loc(),
            Self::Amd64Win(t) => t.as_loc(),
            Self::Arm64(t) => t.as_loc(),
            Self::Arm64Apple(t) => t.as_loc(),
            Self::Rv64(t) => t.as_loc(),
        }
    }

    fn as_sym(&self) -> &'static str {
        match self {
            Self::Amd64Sysv(t) => t.as_sym(),
            Self::Amd64Apple(t) => t.as_sym(),
            Self::Amd64Win(t) => t.as_sym(),
            Self::Arm64(t) => t.as_sym(),
            Self::Arm64Apple(t) => t.as_sym(),
            Self::Rv64(t) => t.as_sym(),
        }
    }
}

impl TargetBackend for Target {
    fn abi0(&self, fn_: &mut Fn, dbg: Option<&mut DebugCtx<'_>>) -> Result<(), CompileError> {
        match self {
            Self::Amd64Sysv(t) => t.abi0(fn_, dbg),
            Self::Amd64Apple(t) => t.abi0(fn_, dbg),
            Self::Amd64Win(t) => t.abi0(fn_, dbg),
            Self::Arm64(t) => t.abi0(fn_, dbg),
            Self::Arm64Apple(t) => t.abi0(fn_, dbg),
            Self::Rv64(t) => t.abi0(fn_, dbg),
        }
    }

    fn abi1(
        &self,
        fn_: &mut Fn,
        types: &IndexVec<TypId, Typ>,
        loop_info: Option<&mut LoopInfo>,
        dbg: Option<&mut DebugCtx<'_>>,
    ) -> Result<(), CompileError> {
        match self {
            Self::Amd64Sysv(t) => t.abi1(fn_, types, loop_info, dbg),
            Self::Amd64Apple(t) => t.abi1(fn_, types, loop_info, dbg),
            Self::Amd64Win(t) => t.abi1(fn_, types, loop_info, dbg),
            Self::Arm64(t) => t.abi1(fn_, types, loop_info, dbg),
            Self::Arm64Apple(t) => t.abi1(fn_, types, loop_info, dbg),
            Self::Rv64(t) => t.abi1(fn_, types, loop_info, dbg),
        }
    }

    fn isel(
        &self,
        fn_: &mut Fn,
        use_info: &mut UseInfo,
        emit_ctx: &mut EmitContext,
        dbg: Option<&mut DebugSink<'_>>,
    ) -> Result<(), CompileError> {
        match self {
            Self::Amd64Sysv(t) => t.isel(fn_, use_info, emit_ctx, dbg),
            Self::Amd64Apple(t) => t.isel(fn_, use_info, emit_ctx, dbg),
            Self::Amd64Win(t) => t.isel(fn_, use_info, emit_ctx, dbg),
            Self::Arm64(t) => t.isel(fn_, use_info, emit_ctx, dbg),
            Self::Arm64Apple(t) => t.isel(fn_, use_info, emit_ctx, dbg),
            Self::Rv64(t) => t.isel(fn_, use_info, emit_ctx, dbg),
        }
    }

    fn emit_fn(
        &self,
        fn_: &Fn,
        cfg: &CfgInfo,
        emit_ctx: &mut EmitContext,
        out: &mut dyn Write,
    ) -> Result<(), CompileError> {
        match self {
            Self::Amd64Sysv(t) => t.emit_fn(fn_, cfg, emit_ctx, out),
            Self::Amd64Apple(t) => t.emit_fn(fn_, cfg, emit_ctx, out),
            Self::Amd64Win(t) => t.emit_fn(fn_, cfg, emit_ctx, out),
            Self::Arm64(t) => t.emit_fn(fn_, cfg, emit_ctx, out),
            Self::Arm64Apple(t) => t.emit_fn(fn_, cfg, emit_ctx, out),
            Self::Rv64(t) => t.emit_fn(fn_, cfg, emit_ctx, out),
        }
    }

    fn emit_fin(
        &self,
        emit_ctx: &mut EmitContext,
        out: &mut dyn Write,
    ) -> Result<(), CompileError> {
        match self {
            Self::Amd64Sysv(t) => t.emit_fin(emit_ctx, out),
            Self::Amd64Apple(t) => t.emit_fin(emit_ctx, out),
            Self::Amd64Win(t) => t.emit_fin(emit_ctx, out),
            Self::Arm64(t) => t.emit_fin(emit_ctx, out),
            Self::Arm64Apple(t) => t.emit_fin(emit_ctx, out),
            Self::Rv64(t) => t.emit_fin(emit_ctx, out),
        }
    }
}
