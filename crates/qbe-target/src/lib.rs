//! Target-specific ABI lowering, instruction selection, and assembly emission.

pub mod arm64;
pub mod backend;

pub use arm64::{Arm64Apple, Arm64Elf};
pub use backend::{Target, TargetBackend};
