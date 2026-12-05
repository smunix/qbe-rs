//! Debug dump flags, borrow-split debug sinks, and QBE IR printer.

use std::io::{self, Write};
use std::ops::{BitAnd, BitAndAssign, BitOr, BitOrAssign};

use crate::arena::{BlkId, ConId, TMP0};
use crate::intern::StringInterner;
use crate::ir::{Con, FloatKind, Fn, Ref};
use crate::jmp::JmpKind;
use crate::op::{Op, ValCls};

/// Bitflags corresponding to C QBE `-d` pass dump selectors (`P M N C G K A I L S R`).
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, Default)]
pub struct DebugFlags(u16);

impl DebugFlags {
    pub const NONE: Self = Self(0);
    pub const P: Self = Self(1 << 0);
    pub const M: Self = Self(1 << 1);
    pub const N: Self = Self(1 << 2);
    pub const C: Self = Self(1 << 3);
    pub const G: Self = Self(1 << 4);
    pub const K: Self = Self(1 << 5);
    pub const A: Self = Self(1 << 6);
    pub const I: Self = Self(1 << 7);
    pub const L: Self = Self(1 << 8);
    pub const S: Self = Self(1 << 9);
    pub const R: Self = Self(1 << 10);
    pub const ALL: Self = Self((1 << 11) - 1);

    /// Parses a `-d` selector string case-insensitively.
    pub fn parse(spec: &str) -> Self {
        spec.chars().fold(Self::NONE, |acc, ch| {
            acc | match ch.to_ascii_uppercase() {
                'P' => Self::P,
                'M' => Self::M,
                'N' => Self::N,
                'C' => Self::C,
                'G' => Self::G,
                'K' => Self::K,
                'A' => Self::A,
                'I' => Self::I,
                'L' => Self::L,
                'S' => Self::S,
                'R' => Self::R,
                _ => Self::NONE,
            }
        })
    }

    #[inline]
    pub const fn any(&self) -> bool {
        self.0 != 0
    }

    #[inline]
    pub const fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0
    }
}

impl BitOr for DebugFlags {
    type Output = Self;

    #[inline]
    fn bitor(self, rhs: Self) -> Self::Output {
        Self(self.0 | rhs.0)
    }
}

impl BitOrAssign for DebugFlags {
    #[inline]
    fn bitor_assign(&mut self, rhs: Self) {
        self.0 |= rhs.0;
    }
}

impl BitAnd for DebugFlags {
    type Output = Self;

    #[inline]
    fn bitand(self, rhs: Self) -> Self::Output {
        Self(self.0 & rhs.0)
    }
}

impl BitAndAssign for DebugFlags {
    #[inline]
    fn bitand_assign(&mut self, rhs: Self) {
        self.0 &= rhs.0;
    }
}

/// Interner-free debug output sink passed alongside `&mut EmitContext` during instruction selection.
pub struct DebugSink<'a> {
    pub flags: DebugFlags,
    pub out: &'a mut dyn Write,
}

impl DebugSink<'_> {
    #[inline]
    pub const fn is_enabled(&self, flag: DebugFlags) -> bool {
        self.flags.contains(flag)
    }
}

/// Full debug dump context carrying flags, symbol interner, and output stream.
pub struct DebugCtx<'a> {
    pub flags: DebugFlags,
    pub interner: &'a StringInterner,
    pub out: &'a mut dyn Write,
}

impl DebugCtx<'_> {
    #[inline]
    pub const fn is_enabled(&self, flag: DebugFlags) -> bool {
        self.flags.contains(flag)
    }

    #[inline]
    pub fn as_sink(&mut self) -> DebugSink<'_> {
        DebugSink {
            flags: self.flags,
            out: self.out,
        }
    }
}

#[inline]
const fn val_cls_char(cls: ValCls) -> char {
    match cls {
        ValCls::Kw => 'w',
        ValCls::Kl => 'l',
        ValCls::Ks => 's',
        ValCls::Kd => 'd',
    }
}

pub fn print_con(
    con: &Con,
    interner: &StringInterner,
    out: &mut (impl Write + ?Sized),
) -> io::Result<()> {
    match *con {
        Con::Undef => Ok(()),
        Con::Addr { sym, offset } => {
            if sym.kind.is_ext() {
                write!(out, "extern ")?;
            }
            if sym.kind.is_thr() {
                write!(out, "thread ")?;
            }
            write!(out, "${}", interner.resolve(sym.id))?;
            if offset != 0 {
                write!(out, "{offset:+}")?;
            }
            Ok(())
        }
        Con::Bits { bits, flt } => match flt {
            FloatKind::Single => write!(out, "s_{:.6}", f32::from_bits(bits as u32)),
            FloatKind::Double => write!(out, "d_{:.6}", f64::from_bits(bits)),
            FloatKind::Int => write!(out, "{}", bits as i64),
        },
    }
}

pub fn print_ref(
    r: Ref,
    fn_: &Fn,
    interner: &StringInterner,
    out: &mut (impl Write + ?Sized),
) -> io::Result<()> {
    match r {
        Ref::None => write!(out, "R"),
        Ref::Tmp(tid) => {
            if tid.as_u32() < TMP0 {
                write!(out, "R{}", tid.as_u32())
            } else {
                write!(out, "%{}", fn_.tmps[tid].name)
            }
        }
        Ref::Con(cid) => {
            if cid == ConId(0) {
                write!(out, "UNDEF")
            } else {
                print_con(&fn_.cons[cid], interner, out)
            }
        }
        Ref::Slot(slot) => write!(out, "S{slot}"),
        Ref::Call(call) => write!(out, "{call:04x}"),
        Ref::Type(tid) => write!(out, ":t{}", tid.as_u32()),
        Ref::Mem(mid) => {
            let mem = &fn_.mems[mid];
            write!(out, "[")?;
            let mut has_prev = false;
            if !matches!(mem.offset, Con::Undef) {
                print_con(&mem.offset, interner, out)?;
                has_prev = true;
            }
            if mem.base != Ref::None {
                if has_prev {
                    write!(out, " + ")?;
                }
                print_ref(mem.base, fn_, interner, out)?;
                has_prev = true;
            }
            if mem.index != Ref::None {
                if has_prev {
                    write!(out, " + ")?;
                }
                write!(out, "{} * ", mem.scale)?;
                print_ref(mem.index, fn_, interner, out)?;
            }
            write!(out, "]")
        }
        Ref::Int(v) => write!(out, "{v}"),
    }
}

/// Prints a function in QBE textual IR format, following `fn_.rpo` when populated.
pub fn print_fn(
    fn_: &Fn,
    interner: &StringInterner,
    out: &mut (impl Write + ?Sized),
) -> io::Result<()> {
    writeln!(out, "function ${}() {{", fn_.name)?;

    let block_order: Vec<BlkId> = if fn_.rpo.is_empty() {
        fn_.blks.indices().collect()
    } else {
        fn_.rpo.clone()
    };

    block_order
        .iter()
        .copied()
        .enumerate()
        .try_for_each(|(pos, bid)| {
            let blk = &fn_.blks[bid];
            let next_bid = block_order.get(pos + 1).copied();
            writeln!(out, "@{}", blk.name)?;

            blk.phis
                .iter()
                .filter(|phi| !phi.is_dead())
                .try_for_each(|phi| {
                    write!(out, "\t")?;
                    print_ref(phi.to, fn_, interner, out)?;
                    write!(out, " ={} phi ", val_cls_char(phi.cls))?;
                    phi.args
                        .iter()
                        .enumerate()
                        .try_for_each(|(idx, &(pred, arg))| {
                            if idx > 0 {
                                write!(out, ", ")?;
                            }
                            write!(out, "@{} ", fn_.blks[pred].name)?;
                            print_ref(arg, fn_, interner, out)
                        })?;
                    writeln!(out)
                })?;

            blk.ins.iter().try_for_each(|ins| {
                write!(out, "\t")?;
                if ins.to != Ref::None {
                    print_ref(ins.to, fn_, interner, out)?;
                    write!(out, " ={} ", val_cls_char(ins.cls))?;
                }
                write!(out, "{}", ins.op.name())?;
                if ins.to == Ref::None
                    && matches!(
                        ins.op,
                        Op::Arg
                            | Op::Swap
                            | Op::Xcmp
                            | Op::Acmp
                            | Op::Acmn
                            | Op::Afcmp
                            | Op::Xtest
                            | Op::Xdiv
                            | Op::Xidiv
                    )
                {
                    write!(out, "{}", val_cls_char(ins.cls))?;
                }
                if ins.arg[0] != Ref::None {
                    write!(out, " ")?;
                    print_ref(ins.arg[0], fn_, interner, out)?;
                }
                if ins.arg[1] != Ref::None {
                    write!(out, ", ")?;
                    print_ref(ins.arg[1], fn_, interner, out)?;
                }
                writeln!(out)
            })?;

            match blk.jmp.kind {
                kind if kind.is_ret() => {
                    write!(out, "\t{}", kind.name())?;
                    if kind != JmpKind::Ret0 || blk.jmp.arg != Ref::None {
                        write!(out, " ")?;
                        print_ref(blk.jmp.arg, fn_, interner, out)?;
                    }
                    if kind == JmpKind::Retc
                        && let Some(retty) = fn_.retty
                    {
                        write!(out, ", :t{}", retty.as_u32())?;
                    }
                    writeln!(out)
                }
                JmpKind::Hlt => writeln!(out, "\thlt"),
                JmpKind::Jmp => {
                    if blk.s1 != next_bid
                        && let Some(s1) = blk.s1
                    {
                        writeln!(out, "\tjmp @{}", fn_.blks[s1].name)?;
                    }
                    Ok(())
                }
                JmpKind::None => Ok(()),
                other => {
                    write!(out, "\t{} ", other.name())?;
                    if other == JmpKind::Jnz {
                        print_ref(blk.jmp.arg, fn_, interner, out)?;
                        write!(out, ", ")?;
                    }
                    if let (Some(s1), Some(s2)) = (blk.s1, blk.s2) {
                        writeln!(out, "@{}, @{}", fn_.blks[s1].name, fn_.blks[s2].name)
                    } else {
                        writeln!(out)
                    }
                }
            }
        })?;

    writeln!(out, "}}")
}
