//! Validated power-of-two alignment newtype and `N_ALIGN = 3` stack-slot helpers.

use crate::arena::N_ALIGN;
use crate::error::CompileError;
use crate::op::Op;

/// Byte width of one stack slot unit (`16 >> (N_ALIGN - 1) = 4` bytes).
pub const SLOT_UNIT_BYTES: u64 = 16u64 >> (N_ALIGN - 1);

/// Exclusive upper bound on constant allocation size matching C QBE's `sz >= INT_MAX - 15` guard (max valid size is `MAX_ALLOC_BYTES - 1`).
pub const MAX_ALLOC_BYTES: u64 = (i32::MAX as u64) - 15;

/// Log2 byte alignment eliminating byte-vs-exponent unit confusion.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Default)]
#[repr(transparent)]
pub struct Align(u8);

impl Align {
    pub const BYTE: Self = Self(0);
    pub const ALIGN2: Self = Self(1);
    pub const ALIGN4: Self = Self(2);
    pub const ALIGN8: Self = Self(3);
    pub const ALIGN16: Self = Self(4);

    /// Constructs an `Align` from a `log2(bytes)` exponent if representable in `u64`.
    #[inline]
    pub const fn from_log2(log2: u8) -> Option<Self> {
        if log2 < 64 { Some(Self(log2)) } else { None }
    }

    #[inline]
    pub const fn log2(self) -> u8 {
        self.0
    }

    #[inline]
    pub const fn bytes(self) -> u64 {
        1u64 << self.0
    }

    /// Strict power-of-two validation bounded by `max_bytes` (used by `data` linkage).
    #[inline]
    pub const fn from_bytes_pow2(bytes: u64, max_bytes: u64) -> Option<Self> {
        if bytes == 0 || bytes > max_bytes || !bytes.is_power_of_two() {
            None
        } else {
            Some(Self(bytes.trailing_zeros() as u8))
        }
    }

    /// Flooring alignment matching C QBE `parsetyp()` (`0` and `1` map to 1-byte alignment).
    #[inline]
    pub const fn from_bytes_flooring(bytes: u64) -> Self {
        if bytes <= 1 {
            Self::BYTE
        } else {
            Self(bytes.ilog2() as u8)
        }
    }
}

/// Maps a stack allocation alignment to `Op::Alloc4`/`Alloc8`/`Alloc16` without silent clamping.
pub fn alloc_op_for_align(align: Align) -> Result<Op, CompileError> {
    match align.log2() {
        0..=2 => Ok(Op::Alloc4),
        3 => Ok(Op::Alloc8),
        4 => Ok(Op::Alloc16),
        _ => Err(CompileError::InvalidInput {
            context: "alloc_op_for_align".into(),
            message: format!(
                "alignment {} bytes exceeds maximum stack allocation alignment (16 bytes)",
                align.bytes()
            ),
        }),
    }
}

/// Converts a byte size into 4-byte stack-slot units under the `N_ALIGN = 3` invariant.
pub fn slot_units_for_size(bytes: u64) -> Result<i32, CompileError> {
    if bytes >= MAX_ALLOC_BYTES {
        return Err(CompileError::InvalidInput {
            context: "slot_units_for_size".into(),
            message: format!("allocation size {bytes} bytes exceeds maximum stack frame size"),
        });
    }
    let units = bytes.div_ceil(SLOT_UNIT_BYTES);
    i32::try_from(units).map_err(|_| CompileError::InvalidInput {
        context: "slot_units_for_size".into(),
        message: format!("allocation size {bytes} bytes overflows 32-bit slot count"),
    })
}
