//! Target metadata descriptor trait and closed target enum.

use std::fmt;
use std::str::FromStr;

use crate::error::CompileError;
use crate::ir::Ref;
use crate::op::Op;

/// Closed set of supported QBE compilation targets.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub enum TargetKind {
    Amd64Sysv,
    Amd64Apple,
    Amd64Win,
    Arm64,
    Arm64Apple,
    Rv64,
}

impl TargetKind {
    pub const ALL: [Self; 6] = [
        Self::Amd64Sysv,
        Self::Amd64Apple,
        Self::Amd64Win,
        Self::Arm64,
        Self::Arm64Apple,
        Self::Rv64,
    ];

    #[inline]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Amd64Sysv => "amd64_sysv",
            Self::Amd64Apple => "amd64_apple",
            Self::Amd64Win => "amd64_win",
            Self::Arm64 => "arm64",
            Self::Arm64Apple => "arm64_apple",
            Self::Rv64 => "rv64",
        }
    }

    #[inline]
    pub const fn as_loc(self) -> &'static str {
        match self {
            Self::Amd64Sysv | Self::Arm64 | Self::Rv64 => ".L",
            Self::Amd64Apple | Self::Amd64Win | Self::Arm64Apple => "L",
        }
    }

    #[inline]
    pub const fn as_sym(self) -> &'static str {
        match self {
            Self::Amd64Apple | Self::Arm64Apple => "_",
            Self::Amd64Sysv | Self::Amd64Win | Self::Arm64 | Self::Rv64 => "",
        }
    }

    #[inline]
    pub const fn is_apple(self) -> bool {
        matches!(self, Self::Amd64Apple | Self::Arm64Apple)
    }

    #[inline]
    pub const fn is_windows(self) -> bool {
        matches!(self, Self::Amd64Win)
    }

    #[inline]
    pub const fn can_sel(self) -> bool {
        matches!(self, Self::Amd64Sysv | Self::Amd64Apple | Self::Amd64Win)
    }

    #[inline]
    pub const fn default_for_host() -> Self {
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            Self::Arm64Apple
        }
        #[cfg(all(target_arch = "aarch64", not(target_os = "macos")))]
        {
            Self::Arm64
        }
        #[cfg(all(target_arch = "x86_64", target_os = "macos"))]
        {
            Self::Amd64Apple
        }
        #[cfg(all(target_arch = "x86_64", target_os = "windows"))]
        {
            Self::Amd64Win
        }
        #[cfg(all(
            target_arch = "x86_64",
            not(target_os = "macos"),
            not(target_os = "windows")
        ))]
        {
            Self::Amd64Sysv
        }
        #[cfg(target_arch = "riscv64")]
        {
            Self::Rv64
        }
        #[cfg(not(any(
            target_arch = "aarch64",
            target_arch = "x86_64",
            target_arch = "riscv64"
        )))]
        {
            Self::Amd64Sysv
        }
    }
}

impl fmt::Display for TargetKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

impl FromStr for TargetKind {
    type Err = CompileError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s {
            "amd64_sysv" => Ok(Self::Amd64Sysv),
            "amd64_apple" => Ok(Self::Amd64Apple),
            "amd64_win" => Ok(Self::Amd64Win),
            "arm64" => Ok(Self::Arm64),
            "arm64_apple" => Ok(Self::Arm64Apple),
            "rv64" => Ok(Self::Rv64),
            _ => Err(CompileError::InvalidInput {
                context: "target".into(),
                message: format!("unknown target '{s}'"),
            }),
        }
    }
}

/// Hardware register-file geometry exposed by a target to `qbe-opt` and `qbe-driver`.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct RegInfo {
    pub gpr0: u8,
    pub ngpr: u8,
    pub fpr0: u8,
    pub nfpr: u8,
    pub rglob: u64,
    pub nrglob: u8,
    pub rsave: &'static [u8],
    pub nrsave: [u8; 2],
}

/// Pure target specification consumed by `qbe-opt` without depending on `qbe-target`.
pub trait TargetSpec {
    fn kind(&self) -> TargetKind;
    fn name(&self) -> &'static str;
    fn reg_info(&self) -> RegInfo;
    fn ret_regs(&self, call_ref: Ref) -> (u64, [u8; 2]);
    fn arg_regs(&self, call_ref: Ref) -> (u64, [u8; 2]);
    fn mem_args(&self, op: Op) -> u8;
    fn can_sel(&self) -> bool;
    fn is_apple(&self) -> bool;
    fn is_windows(&self) -> bool;
    fn as_loc(&self) -> &'static str;
    fn as_sym(&self) -> &'static str;
}
