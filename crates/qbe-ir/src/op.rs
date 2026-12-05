//! QBE value classes, comparison kinds, and declarative opcode metadata tables.

use std::ops::{BitAnd, BitOr, BitOrAssign};

pub use crate::align::{alloc_op_for_align, slot_units_for_size};

/// Full value class lattice including invalid (`Ke`) and unresolved top (`Kx`).
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
#[repr(i8)]
pub enum Cls {
    Ke = -2,
    Kx = -1,
    Kw = 0,
    Kl = 1,
    Ks = 2,
    Kd = 3,
}

impl Cls {
    /// Memory pointer class (`Km = Kl` on all 64-bit QBE targets).
    pub const KM: Self = Self::Kl;

    #[inline]
    pub const fn val_idx(self) -> Option<usize> {
        match self {
            Self::Kw => Some(0),
            Self::Kl => Some(1),
            Self::Ks => Some(2),
            Self::Kd => Some(3),
            Self::Ke | Self::Kx => None,
        }
    }

    #[inline]
    pub const fn is_wide(self) -> bool {
        matches!(self, Self::Kl | Self::Kd)
    }

    #[inline]
    pub const fn is_fp(self) -> bool {
        matches!(self, Self::Ks | Self::Kd)
    }

    #[inline]
    pub const fn kbase(self) -> Option<usize> {
        match self {
            Self::Kw | Self::Kl => Some(0),
            Self::Ks | Self::Kd => Some(1),
            Self::Ke | Self::Kx => None,
        }
    }

    /// Merges two operand classes according to QBE's `Kw`/`Kl` subtyping lattice (`clsmerge`).
    #[inline]
    #[allow(clippy::result_unit_err)]
    pub fn merge(&mut self, other: Cls) -> Result<(), ()> {
        match (*self, other) {
            (Self::Kx, _) => {
                *self = other;
                Ok(())
            }
            (Self::Kw, Self::Kl) | (Self::Kl, Self::Kw) => {
                *self = Self::Kw;
                Ok(())
            }
            (a, b) if a == b => Ok(()),
            _ => Err(()),
        }
    }
}

/// Concrete 4-variant value class used in `Ins.cls` for total indexing into `OpDesc.arg_cls`.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
#[repr(u8)]
pub enum ValCls {
    Kw = 0,
    Kl = 1,
    Ks = 2,
    Kd = 3,
}

impl ValCls {
    #[inline]
    pub const fn as_cls(self) -> Cls {
        match self {
            Self::Kw => Cls::Kw,
            Self::Kl => Cls::Kl,
            Self::Ks => Cls::Ks,
            Self::Kd => Cls::Kd,
        }
    }

    #[inline]
    pub const fn as_idx(self) -> usize {
        self as usize
    }

    #[inline]
    pub const fn is_wide(self) -> bool {
        matches!(self, Self::Kl | Self::Kd)
    }

    #[inline]
    pub const fn is_fp(self) -> bool {
        matches!(self, Self::Ks | Self::Kd)
    }

    #[inline]
    pub const fn kbase(self) -> usize {
        (self as usize) >> 1
    }
}

impl From<ValCls> for Cls {
    #[inline]
    fn from(value: ValCls) -> Self {
        value.as_cls()
    }
}

impl TryFrom<Cls> for ValCls {
    type Error = ();

    #[inline]
    fn try_from(value: Cls) -> Result<Self, Self::Error> {
        match value {
            Cls::Kw => Ok(Self::Kw),
            Cls::Kl => Ok(Self::Kl),
            Cls::Ks => Ok(Self::Ks),
            Cls::Kd => Ok(Self::Kd),
            Cls::Ke | Cls::Kx => Err(()),
        }
    }
}

/// Integer comparison predicates matching C QBE `enum CmpI`.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
#[repr(u8)]
pub enum CmpI {
    Ieq = 0,
    Ine = 1,
    Isge = 2,
    Isgt = 3,
    Isle = 4,
    Islt = 5,
    Iuge = 6,
    Iugt = 7,
    Iule = 8,
    Iult = 9,
}

pub const N_CMP_I: usize = 10;

impl CmpI {
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::Ieq),
            1 => Some(Self::Ine),
            2 => Some(Self::Isge),
            3 => Some(Self::Isgt),
            4 => Some(Self::Isle),
            5 => Some(Self::Islt),
            6 => Some(Self::Iuge),
            7 => Some(Self::Iugt),
            8 => Some(Self::Iule),
            9 => Some(Self::Iult),
            _ => None,
        }
    }

    #[inline]
    pub const fn negate(self) -> Self {
        match self {
            Self::Ieq => Self::Ine,
            Self::Ine => Self::Ieq,
            Self::Isge => Self::Islt,
            Self::Isgt => Self::Isle,
            Self::Isle => Self::Isgt,
            Self::Islt => Self::Isge,
            Self::Iuge => Self::Iult,
            Self::Iugt => Self::Iule,
            Self::Iule => Self::Iugt,
            Self::Iult => Self::Iuge,
        }
    }

    #[inline]
    pub const fn swap(self) -> Self {
        match self {
            Self::Ieq => Self::Ieq,
            Self::Ine => Self::Ine,
            Self::Isge => Self::Isle,
            Self::Isgt => Self::Islt,
            Self::Isle => Self::Isge,
            Self::Islt => Self::Isgt,
            Self::Iuge => Self::Iule,
            Self::Iugt => Self::Iult,
            Self::Iule => Self::Iuge,
            Self::Iult => Self::Iugt,
        }
    }
}

/// Floating-point comparison predicates matching C QBE `enum CmpF`.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
#[repr(u8)]
pub enum CmpF {
    Feq = 0,
    Fge = 1,
    Fgt = 2,
    Fle = 3,
    Flt = 4,
    Fne = 5,
    Fo = 6,
    Fuo = 7,
}

pub const N_CMP_F: usize = 8;
pub const N_CMP: usize = N_CMP_I + N_CMP_F;

impl CmpF {
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::Feq),
            1 => Some(Self::Fge),
            2 => Some(Self::Fgt),
            3 => Some(Self::Fle),
            4 => Some(Self::Flt),
            5 => Some(Self::Fne),
            6 => Some(Self::Fo),
            7 => Some(Self::Fuo),
            _ => None,
        }
    }

    #[inline]
    pub const fn swap(self) -> Self {
        match self {
            Self::Feq => Self::Feq,
            Self::Fge => Self::Fle,
            Self::Fgt => Self::Flt,
            Self::Fle => Self::Fge,
            Self::Flt => Self::Fgt,
            Self::Fne => Self::Fne,
            Self::Fo => Self::Fo,
            Self::Fuo => Self::Fuo,
        }
    }
}

/// Unified comparison predicate spanning integer (`0..10`) and floating-point (`10..18`).
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub enum CmpKind {
    Int(CmpI),
    Flt(CmpF),
}

impl CmpKind {
    #[inline]
    pub const fn index(self) -> usize {
        match self {
            Self::Int(c) => c as usize,
            Self::Flt(c) => N_CMP_I + (c as usize),
        }
    }

    #[inline]
    pub const fn from_index(idx: usize) -> Option<Self> {
        if idx < N_CMP_I {
            match CmpI::from_u8(idx as u8) {
                Some(c) => Some(Self::Int(c)),
                None => None,
            }
        } else if idx < N_CMP {
            match CmpF::from_u8((idx - N_CMP_I) as u8) {
                Some(c) => Some(Self::Flt(c)),
                None => None,
            }
        } else {
            None
        }
    }

    #[inline]
    pub const fn swap(self) -> Self {
        match self {
            Self::Int(c) => Self::Int(c.swap()),
            Self::Flt(c) => Self::Flt(c.swap()),
        }
    }

    #[inline]
    pub const fn negate_int(self) -> Option<CmpI> {
        match self {
            Self::Int(c) => Some(c.negate()),
            Self::Flt(_) => None,
        }
    }
}

/// Bitflag descriptor for algebraic and scheduling properties of an `Op`.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, Default)]
#[repr(transparent)]
pub struct OpFlags(u16);

impl OpFlags {
    pub const NONE: Self = Self(0);
    pub const CAN_FOLD: Self = Self(1 << 0);
    pub const HAS_ID: Self = Self(1 << 1);
    pub const ID_VAL_ONE: Self = Self(1 << 2);
    pub const COMMUTES: Self = Self(1 << 3);
    pub const ASSOC: Self = Self(1 << 4);
    pub const IDEMP: Self = Self(1 << 5);
    pub const CMP_EQ_WL: Self = Self(1 << 6);
    pub const CMP_LGTE_WL: Self = Self(1 << 7);
    pub const EQ_VAL_ONE: Self = Self(1 << 8);
    pub const PINNED: Self = Self(1 << 9);

    #[inline]
    pub const fn from_bits(bits: u16) -> Self {
        Self(bits)
    }

    #[inline]
    pub const fn bits(self) -> u16 {
        self.0
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    #[inline]
    pub const fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0
    }

    #[inline]
    pub const fn can_fold(self) -> bool {
        self.contains(Self::CAN_FOLD)
    }

    #[inline]
    pub const fn has_id(self) -> bool {
        self.contains(Self::HAS_ID)
    }

    #[inline]
    pub const fn id_val_one(self) -> bool {
        self.contains(Self::ID_VAL_ONE)
    }

    #[inline]
    pub const fn commutes(self) -> bool {
        self.contains(Self::COMMUTES)
    }

    #[inline]
    pub const fn assoc(self) -> bool {
        self.contains(Self::ASSOC)
    }

    #[inline]
    pub const fn idemp(self) -> bool {
        self.contains(Self::IDEMP)
    }

    #[inline]
    pub const fn cmp_eq_wl(self) -> bool {
        self.contains(Self::CMP_EQ_WL)
    }

    #[inline]
    pub const fn cmp_lgte_wl(self) -> bool {
        self.contains(Self::CMP_LGTE_WL)
    }

    #[inline]
    pub const fn eq_val_one(self) -> bool {
        self.contains(Self::EQ_VAL_ONE)
    }

    #[inline]
    pub const fn pinned(self) -> bool {
        self.contains(Self::PINNED)
    }
}

impl BitOr for OpFlags {
    type Output = Self;

    #[inline]
    fn bitor(self, rhs: Self) -> Self::Output {
        Self(self.0 | rhs.0)
    }
}

impl BitOrAssign for OpFlags {
    #[inline]
    fn bitor_assign(&mut self, rhs: Self) {
        self.0 |= rhs.0;
    }
}

impl BitAnd for OpFlags {
    type Output = Self;

    #[inline]
    fn bitand(self, rhs: Self) -> Self::Output {
        Self(self.0 & rhs.0)
    }
}

/// Static operand-class and property metadata for an `Op`.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct OpDesc {
    pub name: &'static str,
    pub arg_cls: [[Cls; 4]; 2],
    pub flags: OpFlags,
}

/// Static AMD64 instruction-selection metadata per `Op` (from `ops.h` `X(...)`).
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct Amd64OpInfo {
    pub nmem: u8,
    pub zflag: bool,
    pub lflag: bool,
}

macro_rules! cls_tok {
    (w) => {
        Cls::Kw
    };
    (l) => {
        Cls::Kl
    };
    (s) => {
        Cls::Ks
    };
    (d) => {
        Cls::Kd
    };
    (m) => {
        Cls::KM
    };
    (x) => {
        Cls::Kx
    };
    (e) => {
        Cls::Ke
    };
}

macro_rules! bit_if {
    (0, $flag:expr) => {
        0u16
    };
    (1, $flag:expr) => {
        $flag.bits()
    };
}

macro_rules! bool_tok {
    (0) => {
        false
    };
    (1) => {
        true
    };
}

macro_rules! define_ops {
    (
        $(
            $variant:ident, $name:literal,
            T($a0:ident, $a1:ident, $a2:ident, $a3:ident, $b0:ident, $b1:ident, $b2:ident, $b3:ident),
            F($cf:tt, $hi:tt, $iv:tt, $co:tt, $as:tt, $im:tt, $eq:tt, $lg:tt, $ev:tt, $pn:tt),
            X($nm:expr, $zf:tt, $lf:tt),
            V($vi:tt)
        );* $(;)?
    ) => {
        /// Contiguous QBE opcode enum matching C QBE ops.h order.
        #[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
        #[repr(u16)]
        pub enum Op {
            Xxx = 0,
            $($variant,)*
        }

        pub const N_OP: usize = 1 $(+ { let _ = Op::$variant; 1 })*;

        pub const ALL_OPS: [Op; N_OP] = [
            Op::Xxx,
            $(Op::$variant,)*
        ];

        pub static OP_TABLE: [OpDesc; N_OP] = [
            OpDesc {
                name: "xxx",
                arg_cls: [[Cls::Ke; 4]; 2],
                flags: OpFlags::NONE,
            },
            $(
                OpDesc {
                    name: $name,
                    arg_cls: [
                        [cls_tok!($a0), cls_tok!($a1), cls_tok!($a2), cls_tok!($a3)],
                        [cls_tok!($b0), cls_tok!($b1), cls_tok!($b2), cls_tok!($b3)],
                    ],
                    flags: OpFlags::from_bits(
                        bit_if!($cf, OpFlags::CAN_FOLD)
                            | bit_if!($hi, OpFlags::HAS_ID)
                            | bit_if!($iv, OpFlags::ID_VAL_ONE)
                            | bit_if!($co, OpFlags::COMMUTES)
                            | bit_if!($as, OpFlags::ASSOC)
                            | bit_if!($im, OpFlags::IDEMP)
                            | bit_if!($eq, OpFlags::CMP_EQ_WL)
                            | bit_if!($lg, OpFlags::CMP_LGTE_WL)
                            | bit_if!($ev, OpFlags::EQ_VAL_ONE)
                            | bit_if!($pn, OpFlags::PINNED)
                    ),
                },
            )*
        ];

        pub static AMD64_OP_TABLE: [Amd64OpInfo; N_OP] = [
            Amd64OpInfo { nmem: 0, zflag: false, lflag: false },
            $(
                Amd64OpInfo {
                    nmem: $nm,
                    zflag: bool_tok!($zf),
                    lflag: bool_tok!($lf),
                },
            )*
        ];

        pub static RV64_OP_IMM: [bool; N_OP] = [
            false,
            $(bool_tok!($vi),)*
        ];
    };
}

define_ops! {
    // Arithmetic and Bits
    Add,      "add",      T(w,l,s,d, w,l,s,d), F(1,1,0,1,1,0,0,0,0,0), X(2,1,0), V(1);
    Sub,      "sub",      T(w,l,s,d, w,l,s,d), F(1,1,0,0,0,0,0,0,0,0), X(2,1,0), V(0);
    Neg,      "neg",      T(w,l,s,d, x,x,x,x), F(1,0,0,0,0,0,0,0,0,0), X(1,1,0), V(0);
    Div,      "div",      T(w,l,s,d, w,l,s,d), F(1,1,1,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Rem,      "rem",      T(w,l,e,e, w,l,e,e), F(1,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Udiv,     "udiv",     T(w,l,e,e, w,l,e,e), F(1,1,1,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Urem,     "urem",     T(w,l,e,e, w,l,e,e), F(1,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Mul,      "mul",      T(w,l,s,d, w,l,s,d), F(1,1,1,1,0,0,0,0,0,0), X(2,0,0), V(0);
    And,      "and",      T(w,l,e,e, w,l,e,e), F(1,0,0,1,1,1,0,0,0,0), X(2,1,0), V(1);
    Or,       "or",       T(w,l,e,e, w,l,e,e), F(1,1,0,1,1,1,0,0,0,0), X(2,1,0), V(1);
    Xor,      "xor",      T(w,l,e,e, w,l,e,e), F(1,1,0,1,1,0,0,0,0,0), X(2,1,0), V(1);
    Sar,      "sar",      T(w,l,e,e, w,w,e,e), F(1,1,0,0,0,0,0,0,0,0), X(1,1,0), V(1);
    Shr,      "shr",      T(w,l,e,e, w,w,e,e), F(1,1,0,0,0,0,0,0,0,0), X(1,1,0), V(1);
    Shl,      "shl",      T(w,l,e,e, w,w,e,e), F(1,1,0,0,0,0,0,0,0,0), X(1,1,0), V(1);

    // Comparisons
    Ceqw,     "ceqw",     T(w,w,e,e, w,w,e,e), F(1,1,1,1,0,0,1,0,1,0), X(0,1,0), V(0);
    Cnew,     "cnew",     T(w,w,e,e, w,w,e,e), F(1,1,0,1,0,0,1,0,0,0), X(0,1,0), V(0);
    Csgew,    "csgew",    T(w,w,e,e, w,w,e,e), F(1,0,0,0,0,0,0,1,1,0), X(0,1,0), V(0);
    Csgtw,    "csgtw",    T(w,w,e,e, w,w,e,e), F(1,0,0,0,0,0,0,1,0,0), X(0,1,0), V(0);
    Cslew,    "cslew",    T(w,w,e,e, w,w,e,e), F(1,0,0,0,0,0,0,1,1,0), X(0,1,0), V(0);
    Csltw,    "csltw",    T(w,w,e,e, w,w,e,e), F(1,0,0,0,0,0,0,1,0,0), X(0,1,0), V(1);
    Cugew,    "cugew",    T(w,w,e,e, w,w,e,e), F(1,0,0,0,0,0,0,1,1,0), X(0,1,0), V(0);
    Cugtw,    "cugtw",    T(w,w,e,e, w,w,e,e), F(1,0,0,0,0,0,0,1,0,0), X(0,1,0), V(0);
    Culew,    "culew",    T(w,w,e,e, w,w,e,e), F(1,0,0,0,0,0,0,1,1,0), X(0,1,0), V(0);
    Cultw,    "cultw",    T(w,w,e,e, w,w,e,e), F(1,0,0,0,0,0,0,1,0,0), X(0,1,0), V(1);

    Ceql,     "ceql",     T(l,l,e,e, l,l,e,e), F(1,0,0,1,0,0,1,0,1,0), X(0,1,0), V(0);
    Cnel,     "cnel",     T(l,l,e,e, l,l,e,e), F(1,0,0,1,0,0,1,0,0,0), X(0,1,0), V(0);
    Csgel,    "csgel",    T(l,l,e,e, l,l,e,e), F(1,0,0,0,0,0,0,1,1,0), X(0,1,0), V(0);
    Csgtl,    "csgtl",    T(l,l,e,e, l,l,e,e), F(1,0,0,0,0,0,0,1,0,0), X(0,1,0), V(0);
    Cslel,    "cslel",    T(l,l,e,e, l,l,e,e), F(1,0,0,0,0,0,0,1,1,0), X(0,1,0), V(0);
    Csltl,    "csltl",    T(l,l,e,e, l,l,e,e), F(1,0,0,0,0,0,0,1,0,0), X(0,1,0), V(1);
    Cugel,    "cugel",    T(l,l,e,e, l,l,e,e), F(1,0,0,0,0,0,0,1,1,0), X(0,1,0), V(0);
    Cugtl,    "cugtl",    T(l,l,e,e, l,l,e,e), F(1,0,0,0,0,0,0,1,0,0), X(0,1,0), V(0);
    Culel,    "culel",    T(l,l,e,e, l,l,e,e), F(1,0,0,0,0,0,0,1,1,0), X(0,1,0), V(0);
    Cultl,    "cultl",    T(l,l,e,e, l,l,e,e), F(1,0,0,0,0,0,0,1,0,0), X(0,1,0), V(1);

    Ceqs,     "ceqs",     T(s,s,e,e, s,s,e,e), F(1,0,0,1,0,0,0,0,0,0), X(0,1,0), V(0);
    Cges,     "cges",     T(s,s,e,e, s,s,e,e), F(1,0,0,0,0,0,0,0,0,0), X(0,1,0), V(0);
    Cgts,     "cgts",     T(s,s,e,e, s,s,e,e), F(1,0,0,0,0,0,0,0,0,0), X(0,1,0), V(0);
    Cles,     "cles",     T(s,s,e,e, s,s,e,e), F(1,0,0,0,0,0,0,0,0,0), X(0,1,0), V(0);
    Clts,     "clts",     T(s,s,e,e, s,s,e,e), F(1,0,0,0,0,0,0,0,0,0), X(0,1,0), V(0);
    Cnes,     "cnes",     T(s,s,e,e, s,s,e,e), F(1,0,0,1,0,0,0,0,0,0), X(0,1,0), V(0);
    Cos,      "cos",      T(s,s,e,e, s,s,e,e), F(1,0,0,1,0,0,0,0,0,0), X(0,1,0), V(0);
    Cuos,     "cuos",     T(s,s,e,e, s,s,e,e), F(1,0,0,1,0,0,0,0,0,0), X(0,1,0), V(0);

    Ceqd,     "ceqd",     T(d,d,e,e, d,d,e,e), F(1,0,0,1,0,0,0,0,0,0), X(0,1,0), V(0);
    Cged,     "cged",     T(d,d,e,e, d,d,e,e), F(1,0,0,0,0,0,0,0,0,0), X(0,1,0), V(0);
    Cgtd,     "cgtd",     T(d,d,e,e, d,d,e,e), F(1,0,0,0,0,0,0,0,0,0), X(0,1,0), V(0);
    Cled,     "cled",     T(d,d,e,e, d,d,e,e), F(1,0,0,0,0,0,0,0,0,0), X(0,1,0), V(0);
    Cltd,     "cltd",     T(d,d,e,e, d,d,e,e), F(1,0,0,0,0,0,0,0,0,0), X(0,1,0), V(0);
    Cned,     "cned",     T(d,d,e,e, d,d,e,e), F(1,0,0,1,0,0,0,0,0,0), X(0,1,0), V(0);
    Cod,      "cod",      T(d,d,e,e, d,d,e,e), F(1,0,0,1,0,0,0,0,0,0), X(0,1,0), V(0);
    Cuod,     "cuod",     T(d,d,e,e, d,d,e,e), F(1,0,0,1,0,0,0,0,0,0), X(0,1,0), V(0);

    // Memory
    Storeb,   "storeb",   T(w,e,e,e, m,e,e,e), F(0,0,0,0,0,0,0,0,0,1), X(0,0,1), V(0);
    Storeh,   "storeh",   T(w,e,e,e, m,e,e,e), F(0,0,0,0,0,0,0,0,0,1), X(0,0,1), V(0);
    Storew,   "storew",   T(w,e,e,e, m,e,e,e), F(0,0,0,0,0,0,0,0,0,1), X(0,0,1), V(0);
    Storel,   "storel",   T(l,e,e,e, m,e,e,e), F(0,0,0,0,0,0,0,0,0,1), X(0,0,1), V(0);
    Stores,   "stores",   T(s,e,e,e, m,e,e,e), F(0,0,0,0,0,0,0,0,0,1), X(0,0,1), V(0);
    Stored,   "stored",   T(d,e,e,e, m,e,e,e), F(0,0,0,0,0,0,0,0,0,1), X(0,0,1), V(0);

    Loadsb,   "loadsb",   T(m,m,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,1), X(0,0,1), V(0);
    Loadub,   "loadub",   T(m,m,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,1), X(0,0,1), V(0);
    Loadsh,   "loadsh",   T(m,m,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,1), X(0,0,1), V(0);
    Loaduh,   "loaduh",   T(m,m,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,1), X(0,0,1), V(0);
    Loadsw,   "loadsw",   T(m,m,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,1), X(0,0,1), V(0);
    Loaduw,   "loaduw",   T(m,m,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,1), X(0,0,1), V(0);
    Load,     "load",     T(m,m,m,m, x,x,x,x), F(0,0,0,0,0,0,0,0,0,1), X(0,0,1), V(0);

    // Extensions and Truncations
    Extsb,    "extsb",    T(w,w,e,e, x,x,e,e), F(1,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Extub,    "extub",    T(w,w,e,e, x,x,e,e), F(1,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Extsh,    "extsh",    T(w,w,e,e, x,x,e,e), F(1,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Extuh,    "extuh",    T(w,w,e,e, x,x,e,e), F(1,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Extsw,    "extsw",    T(e,w,e,e, e,x,e,e), F(1,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Extuw,    "extuw",    T(e,w,e,e, e,x,e,e), F(1,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);

    Exts,     "exts",     T(e,e,e,s, e,e,e,x), F(1,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Truncd,   "truncd",   T(e,e,d,e, e,e,x,e), F(1,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Stosi,    "stosi",    T(s,s,e,e, x,x,e,e), F(1,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Stoui,    "stoui",    T(s,s,e,e, x,x,e,e), F(1,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Dtosi,    "dtosi",    T(d,d,e,e, x,x,e,e), F(1,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Dtoui,    "dtoui",    T(d,d,e,e, x,x,e,e), F(1,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Swtof,    "swtof",    T(e,e,w,w, e,e,x,x), F(1,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Uwtof,    "uwtof",    T(e,e,w,w, e,e,x,x), F(1,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Sltof,    "sltof",    T(e,e,l,l, e,e,x,x), F(1,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Ultof,    "ultof",    T(e,e,l,l, e,e,x,x), F(1,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Cast,     "cast",     T(s,d,w,l, x,x,x,x), F(1,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);

    // Stack Allocation
    Alloc4,   "alloc4",   T(e,l,e,e, e,x,e,e), F(0,0,0,0,0,0,0,0,0,1), X(0,0,0), V(0);
    Alloc8,   "alloc8",   T(e,l,e,e, e,x,e,e), F(0,0,0,0,0,0,0,0,0,1), X(0,0,0), V(0);
    Alloc16,  "alloc16",  T(e,l,e,e, e,x,e,e), F(0,0,0,0,0,0,0,0,0,1), X(0,0,0), V(0);

    // Variadic Function Helpers, Copy, and Debug
    Vaarg,    "vaarg",    T(m,m,m,m, x,x,x,x), F(0,0,0,0,0,0,0,0,0,1), X(0,0,0), V(0);
    Vastart,  "vastart",  T(m,e,e,e, x,e,e,e), F(0,0,0,0,0,0,0,0,0,1), X(0,0,0), V(0);
    Copy,     "copy",     T(w,l,s,d, x,x,x,x), F(0,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Dbgloc,   "dbgloc",   T(w,e,e,e, w,e,e,e), F(0,0,0,0,0,0,0,0,0,1), X(0,0,1), V(0);

    // Internal Operations (Nop must stay first to preserve N_PUB_OP boundary)
    Nop,      "nop",      T(x,x,x,x, x,x,x,x), F(0,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Addr,     "addr",     T(m,m,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Blit0,    "blit0",    T(m,e,e,e, m,e,e,e), F(0,0,0,0,0,0,0,0,0,1), X(0,1,0), V(0);
    Blit1,    "blit1",    T(w,e,e,e, x,e,e,e), F(0,0,0,0,0,0,0,0,0,1), X(0,1,0), V(0);
    Sel0,     "sel0",     T(w,e,e,e, x,e,e,e), F(0,0,0,0,0,0,0,0,0,1), X(0,0,0), V(0);
    Sel1,     "sel1",     T(w,l,e,e, w,l,e,e), F(0,0,0,0,0,0,0,0,0,1), X(0,0,0), V(0);
    Swap,     "swap",     T(w,l,s,d, w,l,s,d), F(0,0,0,0,0,0,0,0,0,0), X(1,0,0), V(0);
    Sign,     "sign",     T(w,l,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Salloc,   "salloc",   T(e,l,e,e, e,x,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Xidiv,    "xidiv",    T(w,l,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,0), X(1,0,0), V(0);
    Xdiv,     "xdiv",     T(w,l,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,0), X(1,0,0), V(0);
    Xcmp,     "xcmp",     T(w,l,s,d, w,l,s,d), F(0,0,0,0,0,0,0,0,0,0), X(1,1,0), V(0);
    Xtest,    "xtest",    T(w,l,e,e, w,l,e,e), F(0,0,0,0,0,0,0,0,0,0), X(1,1,0), V(0);
    Acmp,     "acmp",     T(w,l,e,e, w,l,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Acmn,     "acmn",     T(w,l,e,e, w,l,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Afcmp,    "afcmp",    T(e,e,s,d, e,e,s,d), F(0,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Reqz,     "reqz",     T(w,l,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Rnez,     "rnez",     T(w,l,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);

    // Arguments, Parameters, and Calls
    Par,      "par",      T(x,x,x,x, x,x,x,x), F(0,0,0,0,0,0,0,0,0,1), X(0,0,0), V(0);
    Parsb,    "parsb",    T(x,x,x,x, x,x,x,x), F(0,0,0,0,0,0,0,0,0,1), X(0,0,0), V(0);
    Parub,    "parub",    T(x,x,x,x, x,x,x,x), F(0,0,0,0,0,0,0,0,0,1), X(0,0,0), V(0);
    Parsh,    "parsh",    T(x,x,x,x, x,x,x,x), F(0,0,0,0,0,0,0,0,0,1), X(0,0,0), V(0);
    Paruh,    "paruh",    T(x,x,x,x, x,x,x,x), F(0,0,0,0,0,0,0,0,0,1), X(0,0,0), V(0);
    Parc,     "parc",     T(e,x,e,e, e,x,e,e), F(0,0,0,0,0,0,0,0,0,1), X(0,0,0), V(0);
    Pare,     "pare",     T(e,x,e,e, e,x,e,e), F(0,0,0,0,0,0,0,0,0,1), X(0,0,0), V(0);
    Arg,      "arg",      T(w,l,s,d, x,x,x,x), F(0,0,0,0,0,0,0,0,0,1), X(0,0,0), V(0);
    Argsb,    "argsb",    T(w,e,e,e, x,x,x,x), F(0,0,0,0,0,0,0,0,0,1), X(0,0,0), V(0);
    Argub,    "argub",    T(w,e,e,e, x,x,x,x), F(0,0,0,0,0,0,0,0,0,1), X(0,0,0), V(0);
    Argsh,    "argsh",    T(w,e,e,e, x,x,x,x), F(0,0,0,0,0,0,0,0,0,1), X(0,0,0), V(0);
    Arguh,    "arguh",    T(w,e,e,e, x,x,x,x), F(0,0,0,0,0,0,0,0,0,1), X(0,0,0), V(0);
    Argc,     "argc",     T(e,x,e,e, e,l,e,e), F(0,0,0,0,0,0,0,0,0,1), X(0,0,0), V(0);
    Arge,     "arge",     T(e,l,e,e, e,x,e,e), F(0,0,0,0,0,0,0,0,0,1), X(0,0,0), V(0);
    Argv,     "argv",     T(x,x,x,x, x,x,x,x), F(0,0,0,0,0,0,0,0,0,1), X(0,0,0), V(0);
    Call,     "call",     T(m,m,m,m, x,x,x,x), F(0,0,0,0,0,0,0,0,0,1), X(0,0,0), V(0);

    // Flags Setting
    Flagieq,  "flagieq",  T(x,x,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Flagine,  "flagine",  T(x,x,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Flagisge, "flagisge", T(x,x,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Flagisgt, "flagisgt", T(x,x,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Flagisle, "flagisle", T(x,x,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Flagislt, "flagislt", T(x,x,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Flagiuge, "flagiuge", T(x,x,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Flagiugt, "flagiugt", T(x,x,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Flagiule, "flagiule", T(x,x,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Flagiult, "flagiult", T(x,x,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Flagfeq,  "flagfeq",  T(x,x,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Flagfge,  "flagfge",  T(x,x,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Flagfgt,  "flagfgt",  T(x,x,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Flagfle,  "flagfle",  T(x,x,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Flagflt,  "flagflt",  T(x,x,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Flagfne,  "flagfne",  T(x,x,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Flagfo,   "flagfo",   T(x,x,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);
    Flagfuo,  "flagfuo",  T(x,x,e,e, x,x,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,1), V(0);

    // Backend Flag Select (Conditional Move)
    Xselieq,  "xselieq",  T(w,l,e,e, w,l,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Xseline,  "xseline",  T(w,l,e,e, w,l,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Xselisge, "xselisge", T(w,l,e,e, w,l,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Xselisgt, "xselisgt", T(w,l,e,e, w,l,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Xselisle, "xselisle", T(w,l,e,e, w,l,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Xselislt, "xselislt", T(w,l,e,e, w,l,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Xseliuge, "xseliuge", T(w,l,e,e, w,l,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Xseliugt, "xseliugt", T(w,l,e,e, w,l,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Xseliule, "xseliule", T(w,l,e,e, w,l,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Xseliult, "xseliult", T(w,l,e,e, w,l,e,e), F(0,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Xselfeq,  "xselfeq",  T(e,e,s,d, e,e,s,d), F(0,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Xselfge,  "xselfge",  T(e,e,s,d, e,e,s,d), F(0,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Xselfgt,  "xselfgt",  T(e,e,s,d, e,e,s,d), F(0,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Xselfle,  "xselfle",  T(e,e,s,d, e,e,s,d), F(0,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Xselflt,  "xselflt",  T(e,e,s,d, e,e,s,d), F(0,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Xselfne,  "xselfne",  T(e,e,s,d, e,e,s,d), F(0,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Xselfo,   "xselfo",   T(e,e,s,d, e,e,s,d), F(0,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);
    Xselfuo,  "xselfuo",  T(e,e,s,d, e,e,s,d), F(0,0,0,0,0,0,0,0,0,0), X(0,0,0), V(0);
}

/// Discriminant boundary matching C QBE `NPubOp = Onop`.
pub const N_PUB_OP: usize = Op::Nop as usize;

#[inline]
const fn in_range(op: Op, lo: Op, hi: Op) -> bool {
    let x = op as u16;
    x >= (lo as u16) && x <= (hi as u16)
}

impl Op {
    #[inline]
    pub const fn from_u16(raw: u16) -> Option<Self> {
        let idx = raw as usize;
        if idx < N_OP { Some(ALL_OPS[idx]) } else { None }
    }

    #[inline]
    pub fn desc(self) -> &'static OpDesc {
        &OP_TABLE[self as usize]
    }

    #[inline]
    pub fn name(self) -> &'static str {
        self.desc().name
    }

    #[inline]
    pub fn arg_cls(self, arg_idx: usize, cls: ValCls) -> Cls {
        self.desc().arg_cls[arg_idx][cls.as_idx()]
    }

    #[inline]
    pub fn flags(self) -> OpFlags {
        self.desc().flags
    }

    #[inline]
    pub const fn is_public(self) -> bool {
        in_range(self, Self::Add, Self::Dbgloc)
    }

    #[inline]
    pub const fn is_store(self) -> bool {
        in_range(self, Self::Storeb, Self::Stored)
    }

    #[inline]
    pub const fn is_load(self) -> bool {
        in_range(self, Self::Loadsb, Self::Load)
    }

    #[inline]
    pub const fn is_alloc(self) -> bool {
        in_range(self, Self::Alloc4, Self::Alloc16)
    }

    #[inline]
    pub const fn is_ext(self) -> bool {
        in_range(self, Self::Extsb, Self::Extuw)
    }

    #[inline]
    pub const fn is_par(self) -> bool {
        in_range(self, Self::Par, Self::Pare)
    }

    #[inline]
    pub const fn is_par_bh(self) -> bool {
        in_range(self, Self::Parsb, Self::Paruh)
    }

    #[inline]
    pub const fn is_arg(self) -> bool {
        in_range(self, Self::Arg, Self::Argv)
    }

    #[inline]
    pub const fn is_arg_bh(self) -> bool {
        in_range(self, Self::Argsb, Self::Arguh)
    }

    #[inline]
    pub const fn is_cmp_w(self) -> bool {
        in_range(self, Self::Ceqw, Self::Cultw)
    }

    #[inline]
    pub const fn is_cmp_l(self) -> bool {
        in_range(self, Self::Ceql, Self::Cultl)
    }

    #[inline]
    pub const fn is_cmp_s(self) -> bool {
        in_range(self, Self::Ceqs, Self::Cuos)
    }

    #[inline]
    pub const fn is_cmp_d(self) -> bool {
        in_range(self, Self::Ceqd, Self::Cuod)
    }

    #[inline]
    pub const fn is_flag(self) -> bool {
        in_range(self, Self::Flagieq, Self::Flagfuo)
    }

    #[inline]
    pub const fn is_xsel(self) -> bool {
        in_range(self, Self::Xselieq, Self::Xselfuo)
    }

    /// Decomposes a comparison opcode into `(operand_class, predicate)` (`iscmp`).
    #[inline]
    pub const fn is_cmp(self) -> Option<(ValCls, CmpKind)> {
        if self.is_cmp_w() {
            let idx = (self as usize) - (Self::Ceqw as usize);
            match CmpI::from_u8(idx as u8) {
                Some(c) => Some((ValCls::Kw, CmpKind::Int(c))),
                None => None,
            }
        } else if self.is_cmp_l() {
            let idx = (self as usize) - (Self::Ceql as usize);
            match CmpI::from_u8(idx as u8) {
                Some(c) => Some((ValCls::Kl, CmpKind::Int(c))),
                None => None,
            }
        } else if self.is_cmp_s() {
            let idx = (self as usize) - (Self::Ceqs as usize);
            match CmpF::from_u8(idx as u8) {
                Some(c) => Some((ValCls::Ks, CmpKind::Flt(c))),
                None => None,
            }
        } else if self.is_cmp_d() {
            let idx = (self as usize) - (Self::Ceqd as usize);
            match CmpF::from_u8(idx as u8) {
                Some(c) => Some((ValCls::Kd, CmpKind::Flt(c))),
                None => None,
            }
        } else {
            None
        }
    }

    /// Returns the logically negated `Kw`/`Kl` comparison opcode (`cmpwlneg`).
    #[inline]
    pub const fn cmp_wl_neg(self) -> Option<Self> {
        if self.is_cmp_w() {
            let idx = (self as usize) - (Self::Ceqw as usize);
            match CmpI::from_u8(idx as u8) {
                Some(c) => Some(ALL_OPS[(Self::Ceqw as usize) + (c.negate() as usize)]),
                None => None,
            }
        } else if self.is_cmp_l() {
            let idx = (self as usize) - (Self::Ceql as usize);
            match CmpI::from_u8(idx as u8) {
                Some(c) => Some(ALL_OPS[(Self::Ceql as usize) + (c.negate() as usize)]),
                None => None,
            }
        } else {
            None
        }
    }

    #[inline]
    pub const fn flag_cmp(self) -> Option<CmpKind> {
        if self.is_flag() {
            CmpKind::from_index((self as usize) - (Self::Flagieq as usize))
        } else {
            None
        }
    }

    #[inline]
    pub const fn from_flag(cmp: CmpKind) -> Self {
        ALL_OPS[(Self::Flagieq as usize) + cmp.index()]
    }

    #[inline]
    pub const fn xsel_cmp(self) -> Option<CmpKind> {
        if self.is_xsel() {
            CmpKind::from_index((self as usize) - (Self::Xselieq as usize))
        } else {
            None
        }
    }

    #[inline]
    pub const fn from_xsel(cmp: CmpKind) -> Self {
        ALL_OPS[(Self::Xselieq as usize) + cmp.index()]
    }

    /// Returns byte width for load opcodes matching `load.c:46-55` (`loadsz`).
    #[inline]
    pub const fn load_size(self, cls: ValCls) -> Option<u8> {
        match self {
            Self::Loadsb | Self::Loadub => Some(1),
            Self::Loadsh | Self::Loaduh => Some(2),
            Self::Loadsw | Self::Loaduw => Some(4),
            Self::Load => Some(if cls.is_wide() { 8 } else { 4 }),
            _ => None,
        }
    }

    /// Returns byte width for store opcodes matching `load.c:58-67` (`storesz`).
    #[inline]
    pub const fn store_size(self) -> Option<u8> {
        match self {
            Self::Storeb => Some(1),
            Self::Storeh => Some(2),
            Self::Storew | Self::Stores => Some(4),
            Self::Storel | Self::Stored => Some(8),
            _ => None,
        }
    }
}
