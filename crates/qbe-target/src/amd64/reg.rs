//! AMD64 register definitions, calling-convention sets, and opcode metadata.

use qbe_ir::{Op, RegInfo, TMP0};

pub use qbe_ir::{AMD64_OP_TABLE, Amd64OpInfo};

pub const RAX: u8 = 1;
pub const RCX: u8 = 2;
pub const RDX: u8 = 3;
pub const RSI: u8 = 4;
pub const RDI: u8 = 5;
pub const R8: u8 = 6;
pub const R9: u8 = 7;
pub const R10: u8 = 8;
pub const R11: u8 = 9;

pub const RBX: u8 = 10;
pub const R12: u8 = 11;
pub const R13: u8 = 12;
pub const R14: u8 = 13;
pub const R15: u8 = 14;

pub const RBP: u8 = 15;
pub const RSP: u8 = 16;

pub const XMM0: u8 = 17;
pub const XMM1: u8 = 18;
pub const XMM2: u8 = 19;
pub const XMM3: u8 = 20;
pub const XMM4: u8 = 21;
pub const XMM5: u8 = 22;
pub const XMM6: u8 = 23;
pub const XMM7: u8 = 24;
pub const XMM8: u8 = 25;
pub const XMM9: u8 = 26;
pub const XMM10: u8 = 27;
pub const XMM11: u8 = 28;
pub const XMM12: u8 = 29;
pub const XMM13: u8 = 30;
pub const XMM14: u8 = 31;
pub const XMM15: u8 = 32;

// Reserve XMM15 as emitter scratch.
pub const NFPR: u8 = XMM14 - XMM0 + 1;
pub const NGPR: u8 = RSP - RAX + 1;
pub const NFPS: u8 = NFPR;

pub const NGPS_SYSV: u8 = R11 - RAX + 1;
pub const NCLR_SYSV: u8 = R15 - RBX + 1;

// Win64 treats RSI and RDI as callee-saved.
pub const NGPS_WIN: u8 = R11 - RAX + 1 - 2;
pub const NCLR_WIN: u8 = R15 - RBX + 1 + 2;

pub const RGLOB: u64 = (1u64 << RBP) | (1u64 << RSP);
pub const NRGLOB: u8 = 2;

pub static AMD64_SYSV_RSAVE: [u8; (NGPS_SYSV as usize) + (NFPS as usize)] = [
    RDI, RSI, RDX, RCX, R8, R9, R10, R11, RAX, XMM0, XMM1, XMM2, XMM3, XMM4, XMM5, XMM6, XMM7,
    XMM8, XMM9, XMM10, XMM11, XMM12, XMM13, XMM14,
];

pub static AMD64_SYSV_RCLOB: [u8; NCLR_SYSV as usize] = [RBX, R12, R13, R14, R15];

pub static AMD64_WINABI_RSAVE: [u8; (NGPS_WIN as usize) + (NFPS as usize)] = [
    RCX, RDX, R8, R9, R10, R11, RAX, XMM0, XMM1, XMM2, XMM3, XMM4, XMM5, XMM6, XMM7, XMM8, XMM9,
    XMM10, XMM11, XMM12, XMM13, XMM14,
];

pub static AMD64_WINABI_RCLOB: [u8; NCLR_WIN as usize] = [RBX, R12, R13, R14, R15, RSI, RDI];

pub const AMD64_SYSV_REG_INFO: RegInfo = RegInfo {
    gpr0: RAX,
    ngpr: NGPR,
    fpr0: XMM0,
    nfpr: NFPR,
    rglob: RGLOB,
    nrglob: NRGLOB,
    rsave: &AMD64_SYSV_RSAVE,
    nrsave: [NGPS_SYSV, NFPS],
};

pub const AMD64_WIN_REG_INFO: RegInfo = RegInfo {
    gpr0: RAX,
    ngpr: NGPR,
    fpr0: XMM0,
    nfpr: NFPR,
    rglob: RGLOB,
    nrglob: NRGLOB,
    rsave: &AMD64_WINABI_RSAVE,
    nrsave: [NGPS_WIN, NFPS],
};

const _: () = assert!((XMM15 as u32) < TMP0);
const _: () = assert!(AMD64_SYSV_RSAVE.len() == (NGPS_SYSV as usize) + (NFPS as usize));
const _: () = assert!(AMD64_SYSV_RCLOB.len() == (NCLR_SYSV as usize));
const _: () = assert!(AMD64_WINABI_RSAVE.len() == (NGPS_WIN as usize) + (NFPS as usize));
const _: () = assert!(AMD64_WINABI_RCLOB.len() == (NCLR_WIN as usize));

/// Returns the number of memory operands supported by `op` on AMD64.
#[inline]
pub fn amd64_memargs(op: Op) -> u8 {
    AMD64_OP_TABLE[op as usize].nmem
}
