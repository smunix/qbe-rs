//! ARM64 register definitions, calling-convention sets, and logical-immediate validator.

use qbe_ir::{RegInfo, TMP0, ValCls};

pub const R0: u8 = 1;
pub const R1: u8 = 2;
pub const R2: u8 = 3;
pub const R3: u8 = 4;
pub const R4: u8 = 5;
pub const R5: u8 = 6;
pub const R6: u8 = 7;
pub const R7: u8 = 8;
pub const R8: u8 = 9;
pub const R9: u8 = 10;
pub const R10: u8 = 11;
pub const R11: u8 = 12;
pub const R12: u8 = 13;
pub const R13: u8 = 14;
pub const R14: u8 = 15;
pub const R15: u8 = 16;
pub const IP0: u8 = 17;
pub const R16: u8 = IP0;
pub const IP1: u8 = 18;
pub const R17: u8 = IP1;
pub const R18: u8 = 19;
pub const R19: u8 = 20;
pub const R20: u8 = 21;
pub const R21: u8 = 22;
pub const R22: u8 = 23;
pub const R23: u8 = 24;
pub const R24: u8 = 25;
pub const R25: u8 = 26;
pub const R26: u8 = 27;
pub const R27: u8 = 28;
pub const R28: u8 = 29;
pub const FP: u8 = 30;
pub const R29: u8 = FP;
pub const LR: u8 = 31;
pub const R30: u8 = LR;
pub const SP: u8 = 32;

pub const V0: u8 = 33;
pub const V1: u8 = 34;
pub const V2: u8 = 35;
pub const V3: u8 = 36;
pub const V4: u8 = 37;
pub const V5: u8 = 38;
pub const V6: u8 = 39;
pub const V7: u8 = 40;
pub const V8: u8 = 41;
pub const V9: u8 = 42;
pub const V10: u8 = 43;
pub const V11: u8 = 44;
pub const V12: u8 = 45;
pub const V13: u8 = 46;
pub const V14: u8 = 47;
pub const V15: u8 = 48;
pub const V16: u8 = 49;
pub const V17: u8 = 50;
pub const V18: u8 = 51;
pub const V19: u8 = 52;
pub const V20: u8 = 53;
pub const V21: u8 = 54;
pub const V22: u8 = 55;
pub const V23: u8 = 56;
pub const V24: u8 = 57;
pub const V25: u8 = 58;
pub const V26: u8 = 59;
pub const V27: u8 = 60;
pub const V28: u8 = 61;
pub const V29: u8 = 62;
pub const V30: u8 = 63;

/// Emitter-local scratch identifier for `s31`/`d31`, kept outside `0..TMP0` so it never collides with allocatable regs.
pub const V31: u32 = 0x1fff_ffff;

pub const NGPR: u8 = SP - R0 + 1;
pub const NFPR: u8 = V30 - V0 + 1;
pub const NGPS: u8 = (R18 - R0 + 1) + 1;
pub const NFPS: u8 = (V7 - V0 + 1) + (V30 - V16 + 1);
pub const NCLR: u8 = (R28 - R19 + 1) + (V15 - V8 + 1);

pub const RGLOB: u64 = (1u64 << FP) | (1u64 << SP) | (1u64 << IP1) | (1u64 << R18);
pub const NRGLOB: u8 = 4;

pub static ARM64_RSAVE: [u8; (NGPS as usize) + (NFPS as usize)] = [
    R0, R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, IP0, IP1, R18, LR, V0,
    V1, V2, V3, V4, V5, V6, V7, V16, V17, V18, V19, V20, V21, V22, V23, V24, V25, V26, V27, V28,
    V29, V30,
];

pub static ARM64_RCLOB: [u8; NCLR as usize] = [
    R19, R20, R21, R22, R23, R24, R25, R26, R27, R28, V8, V9, V10, V11, V12, V13, V14, V15,
];

pub const ARM64_REG_INFO: RegInfo = RegInfo {
    gpr0: R0,
    ngpr: NGPR,
    fpr0: V0,
    nfpr: NFPR,
    rglob: RGLOB,
    nrglob: NRGLOB,
    rsave: &ARM64_RSAVE,
    nrsave: [NGPS, NFPS],
};

const _: () = assert!((V30 as u32) < TMP0);
const _: () = assert!((RGLOB & ((1u64 << (R8 + 1)) - 1)) == 0);
const _: () = assert!(ARM64_RSAVE.len() == (NGPS as usize) + (NFPS as usize));
const _: () = assert!(ARM64_RCLOB.len() == (NCLR as usize));

/// Tests whether `x` is encodable as an AArch64 logical bitmask immediate for class `cls`.
pub fn arm64_logimm(mut x: u64, cls: ValCls) -> bool {
    if cls == ValCls::Kw {
        x = (x & 0xffff_ffff) | (x << 32);
    }
    if (x & 1) != 0 {
        x = !x;
    }
    if x == 0 {
        return false;
    }
    if x == 0xaaaa_aaaa_aaaa_aaaa {
        return true;
    }
    let n = [
        (0x0000_000f_u64, 0x1111_1111_1111_1111_u64),
        (0x0000_00ff_u64, 0x0101_0101_0101_0101_u64),
        (0x0000_ffff_u64, 0x0001_0001_0001_0001_u64),
        (0xffff_ffff_u64, 0x0000_0001_0000_0001_u64),
    ]
    .into_iter()
    .find_map(|(mask, mult)| {
        let elem = x & mask;
        (mult.wrapping_mul(elem) == x).then_some(elem)
    })
    .unwrap_or(x);
    (n & n.wrapping_add(n.isolate_lowest_one())) == 0
}
