//! Target-specific ABI lowering, instruction selection, and GAS emission.

pub mod amd64;
pub mod arm64;
pub mod backend;
pub mod rv64;

pub use amd64::{Amd64Apple, Amd64Sysv, Amd64Win};
pub use arm64::{Arm64Apple, Arm64Elf};
pub use backend::{Target, TargetBackend};
pub use rv64::Rv64Elf;
