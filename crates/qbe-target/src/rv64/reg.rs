//! RV64 register definitions, calling-convention sets, and immediate-operand table.

use qbe_ir::{RegInfo, TMP0};

pub use qbe_ir::RV64_OP_IMM;

pub const T0: u8 = 1;
pub const T1: u8 = 2;
pub const T2: u8 = 3;
pub const T3: u8 = 4;
pub const T4: u8 = 5;
pub const T5: u8 = 6;

pub const A0: u8 = 7;
pub const A1: u8 = 8;
pub const A2: u8 = 9;
pub const A3: u8 = 10;
pub const A4: u8 = 11;
pub const A5: u8 = 12;
pub const A6: u8 = 13;
pub const A7: u8 = 14;

pub const S1: u8 = 15;
pub const S2: u8 = 16;
pub const S3: u8 = 17;
pub const S4: u8 = 18;
pub const S5: u8 = 19;
pub const S6: u8 = 20;
pub const S7: u8 = 21;
pub const S8: u8 = 22;
pub const S9: u8 = 23;
pub const S10: u8 = 24;
pub const S11: u8 = 25;

pub const FP: u8 = 26;
pub const SP: u8 = 27;
pub const GP: u8 = 28;
pub const TP: u8 = 29;
pub const RA: u8 = 30;

pub const FT0: u8 = 31;
pub const FT1: u8 = 32;
pub const FT2: u8 = 33;
pub const FT3: u8 = 34;
pub const FT4: u8 = 35;
pub const FT5: u8 = 36;
pub const FT6: u8 = 37;
pub const FT7: u8 = 38;
pub const FT8: u8 = 39;
pub const FT9: u8 = 40;
pub const FT10: u8 = 41;

pub const FA0: u8 = 42;
pub const FA1: u8 = 43;
pub const FA2: u8 = 44;
pub const FA3: u8 = 45;
pub const FA4: u8 = 46;
pub const FA5: u8 = 47;
pub const FA6: u8 = 48;
pub const FA7: u8 = 49;

pub const FS0: u8 = 50;
pub const FS1: u8 = 51;
pub const FS2: u8 = 52;
pub const FS3: u8 = 53;
pub const FS4: u8 = 54;
pub const FS5: u8 = 55;
pub const FS6: u8 = 56;
pub const FS7: u8 = 57;
pub const FS8: u8 = 58;
pub const FS9: u8 = 59;
pub const FS10: u8 = 60;
pub const FS11: u8 = 61;

pub const T6: u8 = 62;
pub const FT11: u8 = 63;

pub const NGPR: u8 = RA - T0 + 1;
pub const NFPR: u8 = FS11 - FT0 + 1;
pub const NGPS: u8 = A7 - T0 + 1;
pub const NFPS: u8 = FA7 - FT0 + 1;
pub const NCLR: u8 = (S11 - S1 + 1) + (FS11 - FS0 + 1);

pub const RGLOB: u64 = (1u64 << FP) | (1u64 << SP) | (1u64 << GP) | (1u64 << TP) | (1u64 << RA);
pub const NRGLOB: u8 = 5;

pub static RV64_RSAVE: [u8; (NGPS as usize) + (NFPS as usize)] = [
    T0, T1, T2, T3, T4, T5, A0, A1, A2, A3, A4, A5, A6, A7, FA0, FA1, FA2, FA3, FA4, FA5, FA6, FA7,
    FT0, FT1, FT2, FT3, FT4, FT5, FT6, FT7, FT8, FT9, FT10,
];

pub static RV64_RCLOB: [u8; NCLR as usize] = [
    S1, S2, S3, S4, S5, S6, S7, S8, S9, S10, S11, FS0, FS1, FS2, FS3, FS4, FS5, FS6, FS7, FS8, FS9,
    FS10, FS11,
];

pub const RV64_REG_INFO: RegInfo = RegInfo {
    gpr0: T0,
    ngpr: NGPR,
    fpr0: FT0,
    nfpr: NFPR,
    rglob: RGLOB,
    nrglob: NRGLOB,
    rsave: &RV64_RSAVE,
    nrsave: [NGPS, NFPS],
};

const _: () = assert!((FT11 as u32) < TMP0);
const _: () = assert!(RV64_RSAVE.len() == (NGPS as usize) + (NFPS as usize));
const _: () = assert!(RV64_RCLOB.len() == (NCLR as usize));
