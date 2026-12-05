//! Basic-block terminator jump kinds matching C QBE `JMPS(X)` in `all.h`.

use crate::op::CmpKind;

macro_rules! define_jmps {
    ($($variant:ident => $name:literal),* $(,)?) => {
        /// Terminator jump kind (`JmpKind::None` = `Jxxx`, followed by all named QBE jumps).
        #[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Default)]
        #[repr(u8)]
        pub enum JmpKind {
            #[default]
            None = 0,
            $($variant,)*
        }

        pub const NJMP: usize = 1 $(+ { let _ = JmpKind::$variant; 1 })*;

        pub const ALL_JMPS: [JmpKind; NJMP] = [
            JmpKind::None,
            $(JmpKind::$variant,)*
        ];

        static JMP_NAMES: [&str; NJMP] = [
            "xxx",
            $($name,)*
        ];
    };
}

define_jmps! {
    Retw   => "retw",
    Retl   => "retl",
    Rets   => "rets",
    Retd   => "retd",
    Retsb  => "retsb",
    Retub  => "retub",
    Retsh  => "retsh",
    Retuh  => "retuh",
    Retc   => "retc",
    Ret0   => "ret0",
    Jmp    => "jmp",
    Jnz    => "jnz",
    Jfieq  => "jfieq",
    Jfine  => "jfine",
    Jfisge => "jfisge",
    Jfisgt => "jfisgt",
    Jfisle => "jfisle",
    Jfislt => "jfislt",
    Jfiuge => "jfiuge",
    Jfiugt => "jfiugt",
    Jfiule => "jfiule",
    Jfiult => "jfiult",
    Jffeq  => "jffeq",
    Jffge  => "jffge",
    Jffgt  => "jffgt",
    Jffle  => "jffle",
    Jfflt  => "jfflt",
    Jffne  => "jffne",
    Jffo   => "jffo",
    Jffuo  => "jffuo",
    Hlt    => "hlt",
}

#[inline]
const fn in_range(j: JmpKind, lo: JmpKind, hi: JmpKind) -> bool {
    let x = j as u8;
    x >= (lo as u8) && x <= (hi as u8)
}

impl JmpKind {
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        let idx = raw as usize;
        if idx < NJMP {
            Some(ALL_JMPS[idx])
        } else {
            None
        }
    }

    #[inline]
    pub fn name(self) -> &'static str {
        JMP_NAMES[self as usize]
    }

    #[inline]
    pub const fn is_ret(self) -> bool {
        in_range(self, Self::Retw, Self::Ret0)
    }

    #[inline]
    pub const fn is_ret_bh(self) -> bool {
        in_range(self, Self::Retsb, Self::Retuh)
    }

    #[inline]
    pub const fn is_flag_jmp(self) -> bool {
        in_range(self, Self::Jfieq, Self::Jffuo)
    }

    #[inline]
    pub const fn flag_cmp(self) -> Option<CmpKind> {
        if self.is_flag_jmp() {
            CmpKind::from_index((self as usize) - (Self::Jfieq as usize))
        } else {
            None
        }
    }

    #[inline]
    pub const fn from_flag(cmp: CmpKind) -> Self {
        ALL_JMPS[(Self::Jfieq as usize) + cmp.index()]
    }

    /// Returns the logically negated integer flag jump, or `None` for non-integer/non-flag jumps.
    #[inline]
    pub const fn cmp_negate(self) -> Option<Self> {
        match self.flag_cmp() {
            Some(cmp) => match cmp.negate_int() {
                Some(neg) => Some(Self::from_flag(CmpKind::Int(neg))),
                None => None,
            },
            None => None,
        }
    }

    /// Returns the operand-swapped flag jump, or `None` for non-flag jumps.
    #[inline]
    pub const fn cmp_swap(self) -> Option<Self> {
        match self.flag_cmp() {
            Some(cmp) => Some(Self::from_flag(cmp.swap())),
            None => None,
        }
    }
}
