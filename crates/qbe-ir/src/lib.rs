//! Target-agnostic QBE intermediate representation.

pub mod align;
pub mod arena;
pub mod bitset;
pub mod error;
pub mod intern;
pub mod jmp;
pub mod op;
pub mod typ;

use std::fmt;
use std::str::FromStr;

pub use align::{Align, MAX_ALLOC_BYTES, SLOT_UNIT_BYTES, alloc_op_for_align, slot_units_for_size};
pub use arena::{
    BlkId, ConId, Idx, IndexVec, InsIdx, MemId, N_ALIGN, PhiIdx, SecondaryMap, SymId, TMP0, TmpId,
    TypId,
};
pub use bitset::{BitSet, BitSetOnes};
pub use error::{CompileError, ParseErrorKind};
pub use intern::StringInterner;
pub use jmp::{ALL_JMPS, JmpKind, NJMP};
pub use op::{
    ALL_OPS, AMD64_OP_TABLE, Amd64OpInfo, Cls, CmpF, CmpI, CmpKind, N_CMP, N_CMP_F, N_CMP_I, N_OP,
    N_PUB_OP, OP_TABLE, Op, OpDesc, OpFlags, RV64_OP_IMM, ValCls,
};
pub use typ::{Arm64Hfa, Field, FieldKind, FlatField, FlatFieldIter, Typ};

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

#[cfg(test)]
mod core_primitives {
    use std::str::FromStr;

    use crate::TargetKind;
    use crate::align::{Align, SLOT_UNIT_BYTES, alloc_op_for_align, slot_units_for_size};
    use crate::arena::{
        BlkId, ConId, Idx, IndexVec, InsIdx, MemId, N_ALIGN, PhiIdx, SecondaryMap, SymId, TMP0,
        TmpId, TypId,
    };
    use crate::bitset::BitSet;
    use crate::error::{CompileError, ParseErrorKind};
    use crate::intern::StringInterner;
    use crate::jmp::{ALL_JMPS, JmpKind, NJMP};
    use crate::op::{
        ALL_OPS, AMD64_OP_TABLE, Amd64OpInfo, Cls, CmpF, CmpI, CmpKind, N_CMP, N_CMP_F, N_CMP_I,
        N_OP, N_PUB_OP, OP_TABLE, Op, OpFlags, RV64_OP_IMM, ValCls,
    };
    use crate::typ::{Arm64Hfa, Field, FieldKind, FlatField, Typ};

    #[test]
    fn arenas_index_vec_and_secondary_map() {
        assert_eq!(TMP0, 64);
        assert_eq!(N_ALIGN, 3);

        assert_eq!(BlkId::from_index(7), BlkId(7));
        assert_eq!(BlkId(7).index(), 7);
        assert_eq!(TmpId::from_index(64).index(), 64);
        assert_eq!(ConId::from_index(1).index(), 1);
        assert_eq!(MemId::from_index(2).index(), 2);
        assert_eq!(TypId::from_index(3).index(), 3);
        assert_eq!(SymId::from_index(4).index(), 4);
        assert_eq!(InsIdx::from_index(5).index(), 5);
        assert_eq!(PhiIdx::from_index(6).index(), 6);

        let mut vec: IndexVec<BlkId, &str> = IndexVec::new();
        assert!(vec.is_empty());
        let b0 = vec.push("start");
        let b1 = vec.push("body");
        let b2 = vec.push("exit");
        assert_eq!([b0, b1, b2], [BlkId(0), BlkId(1), BlkId(2)]);
        assert_eq!(vec[b1], "body");
        vec[b1] = "loop";
        assert_eq!(
            vec.iter_enumerated().collect::<Vec<_>>(),
            vec![
                (BlkId(0), &"start"),
                (BlkId(1), &"loop"),
                (BlkId(2), &"exit")
            ]
        );
        assert_eq!(
            vec.indices().collect::<Vec<_>>(),
            vec![BlkId(0), BlkId(1), BlkId(2)]
        );
        assert_eq!(vec.get(BlkId(3)), None);

        let mut map: SecondaryMap<TmpId, i32> = SecondaryMap::with_len_default(2);
        assert_eq!(map[TmpId(0)], 0);
        assert_eq!(map[TmpId(1)], 0);
        map.set(TmpId(4), 42);
        *map.ensure(TmpId(2)) = -7;
        assert_eq!(
            map.iter_enumerated()
                .map(|(k, &v)| (k, v))
                .collect::<Vec<_>>(),
            vec![
                (TmpId(0), 0),
                (TmpId(1), 0),
                (TmpId(2), -7),
                (TmpId(3), 0),
                (TmpId(4), 42),
            ]
        );
        assert_eq!(map.get(TmpId(5)), None);
    }

    #[test]
    fn bitset_multi_word_operations_and_iteration() {
        let mut a = BitSet::new(200);
        assert_eq!(a.word_count(), 4);
        assert_eq!(a.bit_capacity(), 256);
        assert!(a.is_empty());

        [0, 63, 64, 65, 127, 128, 199]
            .into_iter()
            .for_each(|bit| a.set(bit));
        assert_eq!(a.count_ones(), 7);
        assert_eq!(
            a.iter_ones().collect::<Vec<_>>(),
            vec![0, 63, 64, 65, 127, 128, 199]
        );
        assert!(a.contains(64));
        assert!(!a.contains(66));
        assert!(!a.contains(300));

        a.clear(64);
        assert!(!a.contains(64));
        assert_eq!(
            a.iter_ones().collect::<Vec<_>>(),
            vec![0, 63, 65, 127, 128, 199]
        );

        let mut b = BitSet::new(130);
        [63, 64, 128, 129].into_iter().for_each(|bit| b.set(bit));

        let mut unioned = a.clone();
        assert!(unioned.union_with(&b));
        assert!(!unioned.union_with(&b));
        assert_eq!(
            unioned.iter_ones().collect::<Vec<_>>(),
            vec![0, 63, 64, 65, 127, 128, 129, 199]
        );

        let mut inter = a.clone();
        inter.intersect_with(&b);
        assert_eq!(inter.iter_ones().collect::<Vec<_>>(), vec![63, 128]);

        let mut diff = a.clone();
        diff.diff_with(&b);
        assert_eq!(diff.iter_ones().collect::<Vec<_>>(), vec![0, 65, 127, 199]);

        let small_zero = BitSet::new(64);
        let large_zero = BitSet::new(256);
        assert_eq!(small_zero, large_zero);

        a.clear_all();
        assert_eq!(a, small_zero);
        assert_eq!(a.iter_ones().collect::<Vec<_>>(), Vec::<usize>::new());
    }

    #[test]
    fn string_interner_dedup_and_exceeds_4096() {
        let mut interner = StringInterner::new();
        assert!(interner.is_empty());

        let count = 5_120usize;
        let ids: Vec<SymId> = (0..count)
            .map(|i| interner.intern(&format!("sym_{i}")))
            .collect();

        assert_eq!(interner.len(), count);
        let expected_ids: Vec<SymId> = (0..count).map(SymId::from_index).collect();
        assert_eq!(ids, expected_ids);

        let dup_ids: Vec<SymId> = (0..count)
            .map(|i| interner.intern(&format!("sym_{i}")))
            .collect();
        assert_eq!(dup_ids, expected_ids);
        assert_eq!(interner.len(), count);

        let resolved: Vec<String> = expected_ids
            .iter()
            .map(|&id| interner.resolve(id).to_owned())
            .collect();
        let expected_strings: Vec<String> = (0..count).map(|i| format!("sym_{i}")).collect();
        assert_eq!(resolved, expected_strings);
        assert_eq!(interner.lookup("sym_4096"), Some(SymId(4096)));
        assert_eq!(interner.lookup("absent"), None);
        assert_eq!(interner.get(SymId(5_120)), None);
    }

    #[test]
    fn align_pow2_flooring_and_nalign_slot_helpers() {
        assert_eq!(SLOT_UNIT_BYTES, 4);
        assert_eq!(Align::BYTE.log2(), 0);
        assert_eq!(Align::BYTE.bytes(), 1);
        assert_eq!(Align::ALIGN2.bytes(), 2);
        assert_eq!(Align::ALIGN4.bytes(), 4);
        assert_eq!(Align::ALIGN8.bytes(), 8);
        assert_eq!(Align::ALIGN16.bytes(), 16);

        assert_eq!(Align::from_log2(64), None);
        assert_eq!(Align::from_log2(63).map(Align::bytes), Some(1u64 << 63));

        assert_eq!(Align::from_bytes_pow2(128, 127), None);
        assert_eq!(Align::from_bytes_pow2(64, 127), Align::from_log2(6));
        assert_eq!(Align::from_bytes_pow2(0, 127), None);
        assert_eq!(Align::from_bytes_pow2(3, 127), None);
        assert_eq!(Align::from_bytes_pow2(1, 127), Some(Align::BYTE));

        let flooring_cases: Vec<(u64, Align)> = vec![
            (0, Align::BYTE),
            (1, Align::BYTE),
            (2, Align::ALIGN2),
            (3, Align::ALIGN2),
            (4, Align::ALIGN4),
            (6, Align::ALIGN4),
            (7, Align::ALIGN4),
            (8, Align::ALIGN8),
            (15, Align::ALIGN8),
            (16, Align::ALIGN16),
            (31, Align::ALIGN16),
            (32, Align::from_log2(5).unwrap()),
        ];
        let actual_flooring: Vec<(u64, Align)> = flooring_cases
            .iter()
            .map(|&(bytes, _)| (bytes, Align::from_bytes_flooring(bytes)))
            .collect();
        assert_eq!(actual_flooring, flooring_cases);

        assert_eq!(alloc_op_for_align(Align::BYTE).unwrap(), Op::Alloc4);
        assert_eq!(alloc_op_for_align(Align::ALIGN2).unwrap(), Op::Alloc4);
        assert_eq!(alloc_op_for_align(Align::ALIGN4).unwrap(), Op::Alloc4);
        assert_eq!(alloc_op_for_align(Align::ALIGN8).unwrap(), Op::Alloc8);
        assert_eq!(alloc_op_for_align(Align::ALIGN16).unwrap(), Op::Alloc16);

        let err_32 = alloc_op_for_align(Align::from_log2(5).unwrap()).unwrap_err();
        assert_eq!(
            err_32.to_string(),
            "invalid IR input in 'alloc_op_for_align': alignment 32 bytes exceeds maximum stack allocation alignment (16 bytes)"
        );

        assert_eq!(slot_units_for_size(0).unwrap(), 0);
        assert_eq!(slot_units_for_size(1).unwrap(), 1);
        assert_eq!(slot_units_for_size(4).unwrap(), 1);
        assert_eq!(slot_units_for_size(5).unwrap(), 2);
        assert_eq!(slot_units_for_size(16).unwrap(), 4);
        let max_valid_alloc = (i32::MAX as u64) - 16;
        assert_eq!(slot_units_for_size(max_valid_alloc).unwrap(), 536_870_908);
        let err_alloc = slot_units_for_size((i32::MAX as u64) - 15).unwrap_err();
        assert_eq!(
            err_alloc.to_string(),
            "invalid IR input in 'slot_units_for_size': allocation size 2147483632 bytes exceeds maximum stack frame size"
        );
    }

    #[test]
    fn op_table_all_157_ops_predicates_and_load_store_sizes() {
        assert_eq!(N_OP, 158);
        assert_eq!(OP_TABLE.len(), 158);
        assert_eq!(ALL_OPS.len(), 158);
        assert_eq!(N_PUB_OP, 88);
        assert_eq!(N_CMP_I, 10);
        assert_eq!(N_CMP_F, 8);
        assert_eq!(N_CMP, 18);

        assert_eq!(Op::Xxx as usize, 0);
        assert_eq!(Op::Add as usize, 1);
        assert_eq!(Op::Dbgloc as usize, 87);
        assert_eq!(Op::Nop as usize, 88);
        assert_eq!(Op::Xselfuo as usize, 157);

        let expected_names: [&str; 158] = [
            "xxx", "add", "sub", "neg", "div", "rem", "udiv", "urem", "mul", "and", "or", "xor",
            "sar", "shr", "shl", "ceqw", "cnew", "csgew", "csgtw", "cslew", "csltw", "cugew",
            "cugtw", "culew", "cultw", "ceql", "cnel", "csgel", "csgtl", "cslel", "csltl", "cugel",
            "cugtl", "culel", "cultl", "ceqs", "cges", "cgts", "cles", "clts", "cnes", "cos",
            "cuos", "ceqd", "cged", "cgtd", "cled", "cltd", "cned", "cod", "cuod", "storeb",
            "storeh", "storew", "storel", "stores", "stored", "loadsb", "loadub", "loadsh",
            "loaduh", "loadsw", "loaduw", "load", "extsb", "extub", "extsh", "extuh", "extsw",
            "extuw", "exts", "truncd", "stosi", "stoui", "dtosi", "dtoui", "swtof", "uwtof",
            "sltof", "ultof", "cast", "alloc4", "alloc8", "alloc16", "vaarg", "vastart", "copy",
            "dbgloc", "nop", "addr", "blit0", "blit1", "sel0", "sel1", "swap", "sign", "salloc",
            "xidiv", "xdiv", "xcmp", "xtest", "acmp", "acmn", "afcmp", "reqz", "rnez", "par",
            "parsb", "parub", "parsh", "paruh", "parc", "pare", "arg", "argsb", "argub", "argsh",
            "arguh", "argc", "arge", "argv", "call", "flagieq", "flagine", "flagisge", "flagisgt",
            "flagisle", "flagislt", "flagiuge", "flagiugt", "flagiule", "flagiult", "flagfeq",
            "flagfge", "flagfgt", "flagfle", "flagflt", "flagfne", "flagfo", "flagfuo", "xselieq",
            "xseline", "xselisge", "xselisgt", "xselisle", "xselislt", "xseliuge", "xseliugt",
            "xseliule", "xseliult", "xselfeq", "xselfge", "xselfgt", "xselfle", "xselflt",
            "xselfne", "xselfo", "xselfuo",
        ];
        let actual_names: Vec<&str> = OP_TABLE.iter().map(|d| d.name).collect();
        assert_eq!(actual_names.as_slice(), &expected_names);

        assert_eq!(
            ALL_OPS.iter().copied().filter(|op| op.is_public()).count(),
            87
        );
        assert_eq!(
            ALL_OPS
                .iter()
                .copied()
                .filter(|op| op.is_store())
                .collect::<Vec<_>>(),
            vec![
                Op::Storeb,
                Op::Storeh,
                Op::Storew,
                Op::Storel,
                Op::Stores,
                Op::Stored
            ]
        );
        assert_eq!(
            ALL_OPS
                .iter()
                .copied()
                .filter(|op| op.is_load())
                .collect::<Vec<_>>(),
            vec![
                Op::Loadsb,
                Op::Loadub,
                Op::Loadsh,
                Op::Loaduh,
                Op::Loadsw,
                Op::Loaduw,
                Op::Load,
            ]
        );
        assert_eq!(
            ALL_OPS
                .iter()
                .copied()
                .filter(|op| op.is_alloc())
                .collect::<Vec<_>>(),
            vec![Op::Alloc4, Op::Alloc8, Op::Alloc16]
        );
        assert_eq!(
            ALL_OPS
                .iter()
                .copied()
                .filter(|op| op.is_ext())
                .collect::<Vec<_>>(),
            vec![
                Op::Extsb,
                Op::Extub,
                Op::Extsh,
                Op::Extuh,
                Op::Extsw,
                Op::Extuw
            ]
        );
        assert_eq!(
            ALL_OPS
                .iter()
                .copied()
                .filter(|op| op.is_par())
                .collect::<Vec<_>>(),
            vec![
                Op::Par,
                Op::Parsb,
                Op::Parub,
                Op::Parsh,
                Op::Paruh,
                Op::Parc,
                Op::Pare
            ]
        );
        assert_eq!(
            ALL_OPS
                .iter()
                .copied()
                .filter(|op| op.is_par_bh())
                .collect::<Vec<_>>(),
            vec![Op::Parsb, Op::Parub, Op::Parsh, Op::Paruh]
        );
        assert_eq!(
            ALL_OPS
                .iter()
                .copied()
                .filter(|op| op.is_arg())
                .collect::<Vec<_>>(),
            vec![
                Op::Arg,
                Op::Argsb,
                Op::Argub,
                Op::Argsh,
                Op::Arguh,
                Op::Argc,
                Op::Arge,
                Op::Argv,
            ]
        );
        assert_eq!(
            ALL_OPS
                .iter()
                .copied()
                .filter(|op| op.is_arg_bh())
                .collect::<Vec<_>>(),
            vec![Op::Argsb, Op::Argub, Op::Argsh, Op::Arguh]
        );
        assert_eq!(
            ALL_OPS
                .iter()
                .copied()
                .filter(|op| op.is_cmp_w())
                .collect::<Vec<_>>(),
            vec![
                Op::Ceqw,
                Op::Cnew,
                Op::Csgew,
                Op::Csgtw,
                Op::Cslew,
                Op::Csltw,
                Op::Cugew,
                Op::Cugtw,
                Op::Culew,
                Op::Cultw,
            ]
        );
        assert_eq!(
            ALL_OPS
                .iter()
                .copied()
                .filter(|op| op.is_cmp_l())
                .collect::<Vec<_>>(),
            vec![
                Op::Ceql,
                Op::Cnel,
                Op::Csgel,
                Op::Csgtl,
                Op::Cslel,
                Op::Csltl,
                Op::Cugel,
                Op::Cugtl,
                Op::Culel,
                Op::Cultl,
            ]
        );
        assert_eq!(
            ALL_OPS
                .iter()
                .copied()
                .filter(|op| op.is_cmp_s())
                .collect::<Vec<_>>(),
            vec![
                Op::Ceqs,
                Op::Cges,
                Op::Cgts,
                Op::Cles,
                Op::Clts,
                Op::Cnes,
                Op::Cos,
                Op::Cuos
            ]
        );
        assert_eq!(
            ALL_OPS
                .iter()
                .copied()
                .filter(|op| op.is_cmp_d())
                .collect::<Vec<_>>(),
            vec![
                Op::Ceqd,
                Op::Cged,
                Op::Cgtd,
                Op::Cled,
                Op::Cltd,
                Op::Cned,
                Op::Cod,
                Op::Cuod
            ]
        );
        assert_eq!(
            ALL_OPS.iter().copied().filter(|op| op.is_flag()).count(),
            18
        );
        assert_eq!(
            ALL_OPS.iter().copied().filter(|op| op.is_xsel()).count(),
            18
        );

        assert_eq!(
            Op::Add.desc().arg_cls,
            [
                [Cls::Kw, Cls::Kl, Cls::Ks, Cls::Kd],
                [Cls::Kw, Cls::Kl, Cls::Ks, Cls::Kd],
            ]
        );
        assert_eq!(
            Op::Add.flags(),
            OpFlags::CAN_FOLD | OpFlags::HAS_ID | OpFlags::COMMUTES | OpFlags::ASSOC
        );
        assert_eq!(
            AMD64_OP_TABLE[Op::Add as usize],
            Amd64OpInfo {
                nmem: 2,
                zflag: true,
                lflag: false
            }
        );
        assert!(RV64_OP_IMM[Op::Add as usize]);
        assert!(!RV64_OP_IMM[Op::Sub as usize]);
        assert!(RV64_OP_IMM[Op::Csltw as usize]);
        assert!(RV64_OP_IMM[Op::Cultl as usize]);
        assert_eq!(
            Op::Ceqw.flags(),
            OpFlags::CAN_FOLD
                | OpFlags::HAS_ID
                | OpFlags::ID_VAL_ONE
                | OpFlags::COMMUTES
                | OpFlags::CMP_EQ_WL
                | OpFlags::EQ_VAL_ONE
        );
        assert_eq!(Op::Storeb.flags(), OpFlags::PINNED);
        assert_eq!(Op::Storeb.arg_cls(0, ValCls::Kw), Cls::Kw);
        assert_eq!(Op::Storeb.arg_cls(1, ValCls::Kw), Cls::Kl);
        assert_eq!(Op::Argc.arg_cls(1, ValCls::Kl), Cls::Kl);
        assert_eq!(Op::Cast.arg_cls(0, ValCls::Kw), Cls::Ks);
        assert_eq!(Op::Cast.arg_cls(0, ValCls::Ks), Cls::Kw);

        assert_eq!(Op::Loadsb.load_size(ValCls::Kw), Some(1));
        assert_eq!(Op::Loadub.load_size(ValCls::Kl), Some(1));
        assert_eq!(Op::Loadsh.load_size(ValCls::Kw), Some(2));
        assert_eq!(Op::Loaduh.load_size(ValCls::Kl), Some(2));
        assert_eq!(Op::Loadsw.load_size(ValCls::Kl), Some(4));
        assert_eq!(Op::Loaduw.load_size(ValCls::Kw), Some(4));
        assert_eq!(Op::Load.load_size(ValCls::Kw), Some(4));
        assert_eq!(Op::Load.load_size(ValCls::Ks), Some(4));
        assert_eq!(Op::Load.load_size(ValCls::Kl), Some(8));
        assert_eq!(Op::Load.load_size(ValCls::Kd), Some(8));
        assert_eq!(Op::Add.load_size(ValCls::Kw), None);

        assert_eq!(Op::Storeb.store_size(), Some(1));
        assert_eq!(Op::Storeh.store_size(), Some(2));
        assert_eq!(Op::Storew.store_size(), Some(4));
        assert_eq!(Op::Stores.store_size(), Some(4));
        assert_eq!(Op::Storel.store_size(), Some(8));
        assert_eq!(Op::Stored.store_size(), Some(8));
        assert_eq!(Op::Load.store_size(), None);

        assert_eq!(
            Op::Csltl.is_cmp(),
            Some((ValCls::Kl, CmpKind::Int(CmpI::Islt)))
        );
        assert_eq!(
            Op::Cuod.is_cmp(),
            Some((ValCls::Kd, CmpKind::Flt(CmpF::Fuo)))
        );
        assert_eq!(Op::Add.is_cmp(), None);
        assert_eq!(Op::Csltw.cmp_wl_neg(), Some(Op::Csgew));
        assert_eq!(Op::Culel.cmp_wl_neg(), Some(Op::Cugtl));
        assert_eq!(Op::Ceqs.cmp_wl_neg(), None);
        assert_eq!(CmpKind::Int(CmpI::Islt).swap(), CmpKind::Int(CmpI::Isgt));
        assert_eq!(CmpKind::Flt(CmpF::Fge).swap(), CmpKind::Flt(CmpF::Fle));

        let mut merged = Cls::Kx;
        assert_eq!(merged.merge(Cls::Kl), Ok(()));
        assert_eq!(merged, Cls::Kl);
        assert_eq!(merged.merge(Cls::Kw), Ok(()));
        assert_eq!(merged, Cls::Kw);
        assert_eq!(merged.merge(Cls::Kd), Err(()));
        assert_eq!(ValCls::try_from(Cls::Kd), Ok(ValCls::Kd));
        assert_eq!(ValCls::try_from(Cls::Kx), Err(()));
    }

    #[test]
    fn jmp_kind_all_31_named_jumps_and_helpers() {
        assert_eq!(NJMP, 32);
        assert_eq!(ALL_JMPS.len(), 32);

        let expected_names: [&str; 32] = [
            "xxx", "retw", "retl", "rets", "retd", "retsb", "retub", "retsh", "retuh", "retc",
            "ret0", "jmp", "jnz", "jfieq", "jfine", "jfisge", "jfisgt", "jfisle", "jfislt",
            "jfiuge", "jfiugt", "jfiule", "jfiult", "jffeq", "jffge", "jffgt", "jffle", "jfflt",
            "jffne", "jffo", "jffuo", "hlt",
        ];
        let actual_names: Vec<&str> = ALL_JMPS.iter().map(|j| j.name()).collect();
        assert_eq!(actual_names.as_slice(), &expected_names);

        assert_eq!(
            ALL_JMPS
                .iter()
                .copied()
                .filter(|j| j.is_ret())
                .collect::<Vec<_>>(),
            vec![
                JmpKind::Retw,
                JmpKind::Retl,
                JmpKind::Rets,
                JmpKind::Retd,
                JmpKind::Retsb,
                JmpKind::Retub,
                JmpKind::Retsh,
                JmpKind::Retuh,
                JmpKind::Retc,
                JmpKind::Ret0,
            ]
        );
        assert_eq!(
            ALL_JMPS
                .iter()
                .copied()
                .filter(|j| j.is_ret_bh())
                .collect::<Vec<_>>(),
            vec![
                JmpKind::Retsb,
                JmpKind::Retub,
                JmpKind::Retsh,
                JmpKind::Retuh
            ]
        );
        assert_eq!(
            ALL_JMPS.iter().copied().filter(|j| j.is_flag_jmp()).count(),
            18
        );

        let neg_pairs = [
            (JmpKind::Jfieq, JmpKind::Jfine),
            (JmpKind::Jfisge, JmpKind::Jfislt),
            (JmpKind::Jfisgt, JmpKind::Jfisle),
            (JmpKind::Jfiuge, JmpKind::Jfiult),
            (JmpKind::Jfiugt, JmpKind::Jfiule),
        ];
        neg_pairs.into_iter().for_each(|(a, b)| {
            assert_eq!(a.cmp_negate(), Some(b));
            assert_eq!(b.cmp_negate(), Some(a));
        });
        assert_eq!(JmpKind::Jfflt.cmp_negate(), None);
        assert_eq!(JmpKind::Jmp.cmp_negate(), None);
        assert_eq!(JmpKind::Jffge.cmp_swap(), Some(JmpKind::Jffle));
        assert_eq!(JmpKind::from_flag(CmpKind::Flt(CmpF::Fuo)), JmpKind::Jffuo);
        assert_eq!(JmpKind::Jffuo.flag_cmp(), Some(CmpKind::Flt(CmpF::Fuo)));
    }

    #[test]
    fn rle_typ_large_array_overflow_and_arm64_hfa() {
        let mut types: IndexVec<TypId, Typ> = IndexVec::new();

        let buf = Typ::compute_layout(
            "buf".into(),
            false,
            None,
            &[vec![(FieldKind::Byte, 1_073_741_824)]],
            &types,
            "test.ssa",
            1,
            0..10,
        )
        .unwrap();
        assert_eq!(buf.size, 1_073_741_824);
        assert_eq!(buf.align, Align::BYTE);
        assert!(!buf.is_dark);
        assert!(!buf.is_union);
        assert_eq!(
            buf.fields,
            vec![vec![Field {
                kind: FieldKind::Byte,
                len: 1,
                count: 1_073_741_824
            }]]
        );
        let flat_16: Vec<FlatField> = buf.iter_flat_fields_up_to(0, 16, &types).collect();
        let expected_16: Vec<FlatField> = (0u64..16)
            .map(|offset| FlatField {
                kind: FieldKind::Byte,
                offset,
                len: 1,
            })
            .collect();
        assert_eq!(flat_16, expected_16);
        assert_eq!(buf.classify_arm64_hfa(&types), None);

        let inner = Typ::compute_layout(
            "inner".into(),
            false,
            None,
            &[vec![(FieldKind::Word, 1), (FieldKind::Byte, 1)]],
            &types,
            "test.ssa",
            2,
            0..10,
        )
        .unwrap();
        assert_eq!(inner.size, 8);
        assert_eq!(inner.align, Align::ALIGN4);
        let inner_id = types.push(inner);

        let outer = Typ::compute_layout(
            "outer".into(),
            false,
            None,
            &[vec![(FieldKind::Typ(inner_id), 1), (FieldKind::Word, 1)]],
            &types,
            "test.ssa",
            3,
            0..10,
        )
        .unwrap();
        assert_eq!(outer.size, 12);
        assert_eq!(
            outer
                .iter_flat_fields_up_to(0, 16, &types)
                .collect::<Vec<_>>(),
            vec![
                FlatField {
                    kind: FieldKind::Word,
                    offset: 0,
                    len: 4
                },
                FlatField {
                    kind: FieldKind::Byte,
                    offset: 4,
                    len: 1
                },
                FlatField {
                    kind: FieldKind::Word,
                    offset: 8,
                    len: 4
                },
            ]
        );

        let union_ty = Typ::compute_layout(
            "u".into(),
            true,
            None,
            &[vec![(FieldKind::Byte, 9)], vec![(FieldKind::Long, 1)]],
            &types,
            "test.ssa",
            4,
            0..10,
        )
        .unwrap();
        assert!(union_ty.is_union);
        assert_eq!(union_ty.align, Align::ALIGN8);
        assert_eq!(union_ty.size, 16);

        let overflow = Typ::compute_layout(
            "huge".into(),
            false,
            None,
            &[vec![(FieldKind::Long, (u64::MAX / 8) + 1)]],
            &types,
            "overflow.ssa",
            7,
            12..20,
        )
        .unwrap_err();
        assert_eq!(
            overflow.to_string(),
            "overflow.ssa:7: parse error: aggregate type ':huge' size overflows u64"
        );
        match overflow {
            CompileError::Parse {
                filename,
                line,
                span,
                kind,
            } => {
                assert_eq!(filename, "overflow.ssa");
                assert_eq!(line, 7);
                assert_eq!(span, 12..20);
                assert_eq!(
                    kind,
                    ParseErrorKind::TypeSizeOverflow {
                        type_name: "huge".into()
                    }
                );
            }
            other => panic!("expected Parse error, got {other:?}"),
        }

        let tail_overflow = Typ::compute_layout(
            "tail".into(),
            false,
            Some(Align::ALIGN8),
            &[vec![(FieldKind::Byte, u64::MAX - 2)]],
            &types,
            "overflow.ssa",
            8,
            0..5,
        )
        .unwrap_err();
        assert_eq!(
            tail_overflow.to_string(),
            "overflow.ssa:8: parse error: aggregate type ':tail' size overflows u64"
        );

        let hfa_d4 = Typ::compute_layout(
            "d4".into(),
            false,
            None,
            &[vec![(FieldKind::Double, 4)]],
            &types,
            "hfa.ssa",
            1,
            0..1,
        )
        .unwrap();
        assert_eq!(hfa_d4.size, 32);
        assert_eq!(
            hfa_d4.classify_arm64_hfa(&types),
            Some(Arm64Hfa {
                base: Cls::Kd,
                count: 4
            })
        );

        let hfa_d5 = Typ::compute_layout(
            "d5".into(),
            false,
            None,
            &[vec![(FieldKind::Double, 5)]],
            &types,
            "hfa.ssa",
            2,
            0..1,
        )
        .unwrap();
        assert_eq!(hfa_d5.size, 40);
        assert_eq!(hfa_d5.classify_arm64_hfa(&types), None);

        let mixed = Typ::compute_layout(
            "ds".into(),
            false,
            None,
            &[vec![(FieldKind::Double, 1), (FieldKind::Single, 1)]],
            &types,
            "hfa.ssa",
            3,
            0..1,
        )
        .unwrap();
        assert_eq!(mixed.classify_arm64_hfa(&types), None);

        let empty_non_dark = Typ::compute_layout(
            "empty".into(),
            false,
            None,
            &[vec![]],
            &types,
            "hfa.ssa",
            4,
            0..1,
        )
        .unwrap();
        assert_eq!(empty_non_dark.size, 0);
        assert!(!empty_non_dark.is_dark);
        assert_eq!(
            empty_non_dark.classify_arm64_hfa(&types),
            Some(Arm64Hfa {
                base: Cls::Kx,
                count: 0
            })
        );

        let empty_dark = Typ::dark("magic".into(), Align::BYTE, 0);
        assert!(empty_dark.is_dark);
        assert_eq!(empty_dark.size, 0);
        assert_eq!(empty_dark.classify_arm64_hfa(&types), None);
    }

    #[test]
    fn flat_field_iter_nested_multi_arm_unions_and_max_bytes_reset() {
        let mut types: IndexVec<TypId, Typ> = IndexVec::new();

        // type :un = { { s } { b } }; type :st = { s, :un }
        let un = Typ::compute_layout(
            "un".into(),
            true,
            None,
            &[vec![(FieldKind::Single, 1)], vec![(FieldKind::Byte, 1)]],
            &types,
            "nested_union.ssa",
            1,
            0..20,
        )
        .unwrap();
        assert_eq!(un.size, 4);
        assert_eq!(un.align, Align::ALIGN4);
        let un_id = types.push(un);

        let st = Typ::compute_layout(
            "st".into(),
            false,
            None,
            &[vec![(FieldKind::Single, 1), (FieldKind::Typ(un_id), 1)]],
            &types,
            "nested_union.ssa",
            2,
            0..20,
        )
        .unwrap();
        assert_eq!(st.size, 8);
        assert_eq!(
            st.iter_flat_fields_up_to(0, 16, &types).collect::<Vec<_>>(),
            vec![
                FlatField {
                    kind: FieldKind::Single,
                    offset: 0,
                    len: 4
                },
                FlatField {
                    kind: FieldKind::Single,
                    offset: 4,
                    len: 4
                },
                FlatField {
                    kind: FieldKind::Byte,
                    offset: 4,
                    len: 1
                },
            ]
        );

        // abi5.ssa: type :un9 = { { b } { s } }; type :st9 = { w, :un9 }
        let un9 = Typ::compute_layout(
            "un9".into(),
            true,
            None,
            &[vec![(FieldKind::Byte, 1)], vec![(FieldKind::Single, 1)]],
            &types,
            "abi5.ssa",
            1,
            0..20,
        )
        .unwrap();
        assert_eq!(un9.size, 4);
        assert_eq!(un9.align, Align::ALIGN4);
        let un9_id = types.push(un9);

        let st9 = Typ::compute_layout(
            "st9".into(),
            false,
            None,
            &[vec![(FieldKind::Word, 1), (FieldKind::Typ(un9_id), 1)]],
            &types,
            "abi5.ssa",
            2,
            0..20,
        )
        .unwrap();
        assert_eq!(st9.size, 8);
        assert_eq!(
            st9.iter_flat_fields_up_to(0, 16, &types)
                .collect::<Vec<_>>(),
            vec![
                FlatField {
                    kind: FieldKind::Word,
                    offset: 0,
                    len: 4
                },
                FlatField {
                    kind: FieldKind::Byte,
                    offset: 4,
                    len: 1
                },
                FlatField {
                    kind: FieldKind::Single,
                    offset: 4,
                    len: 4
                },
            ]
        );

        // Nested union crossing max_bytes=16: arm 0 crosses 16 from start_offset=8,
        // arm 1 restarts at start_offset=8 (< 16) and must still be visited.
        let u_cross = Typ::compute_layout(
            "u_cross".into(),
            true,
            None,
            &[
                vec![(FieldKind::Long, 3)],
                vec![(FieldKind::Word, 1), (FieldKind::Byte, 1)],
            ],
            &types,
            "cross.ssa",
            1,
            0..20,
        )
        .unwrap();
        assert_eq!(u_cross.size, 24);
        assert_eq!(u_cross.align, Align::ALIGN8);
        let u_cross_id = types.push(u_cross);

        let s_cross = Typ::compute_layout(
            "s_cross".into(),
            false,
            None,
            &[vec![
                (FieldKind::Word, 1),
                (FieldKind::Typ(u_cross_id), 1),
                (FieldKind::Word, 1),
            ]],
            &types,
            "cross.ssa",
            2,
            0..20,
        )
        .unwrap();
        assert_eq!(s_cross.size, 40);
        assert_eq!(
            s_cross
                .iter_flat_fields_up_to(0, 16, &types)
                .collect::<Vec<_>>(),
            vec![
                FlatField {
                    kind: FieldKind::Word,
                    offset: 0,
                    len: 4
                },
                FlatField {
                    kind: FieldKind::Pad,
                    offset: 4,
                    len: 4
                },
                FlatField {
                    kind: FieldKind::Long,
                    offset: 8,
                    len: 8
                },
                FlatField {
                    kind: FieldKind::Word,
                    offset: 8,
                    len: 4
                },
                FlatField {
                    kind: FieldKind::Byte,
                    offset: 12,
                    len: 1
                },
            ]
        );

        // Nested union whose completed arm 0 ends exactly at max_bytes=8 while arm 1 restarts at 4.
        assert_eq!(
            st.iter_flat_fields_up_to(0, 8, &types).collect::<Vec<_>>(),
            vec![
                FlatField {
                    kind: FieldKind::Single,
                    offset: 0,
                    len: 4
                },
                FlatField {
                    kind: FieldKind::Single,
                    offset: 4,
                    len: 4
                },
                FlatField {
                    kind: FieldKind::Byte,
                    offset: 4,
                    len: 1
                },
            ]
        );
    }

    #[test]
    fn flat_field_iter_zero_size_nested_type_bomb_is_o1() {
        let mut types: IndexVec<TypId, Typ> = IndexVec::new();

        // type :empty = {}; type :bomb = { :empty 1000000000, w }
        let empty = Typ::compute_layout(
            "empty".into(),
            false,
            None,
            &[vec![]],
            &types,
            "bomb.ssa",
            1,
            0..10,
        )
        .unwrap();
        assert_eq!(empty.size, 0);
        let empty_id = types.push(empty);

        let bomb = Typ::compute_layout(
            "bomb".into(),
            false,
            None,
            &[vec![
                (FieldKind::Typ(empty_id), 1_000_000_000),
                (FieldKind::Word, 1),
            ]],
            &types,
            "bomb.ssa",
            2,
            0..25,
        )
        .unwrap();
        assert_eq!(bomb.size, 4);
        assert_eq!(
            bomb.iter_flat_fields_up_to(0, 16, &types)
                .collect::<Vec<_>>(),
            vec![FlatField {
                offset: 0,
                kind: FieldKind::Word,
                len: 4,
            }]
        );
    }

    #[test]
    fn target_kind_six_pure_metadata_methods() {
        let rows: Vec<_> = TargetKind::ALL
            .into_iter()
            .map(|t| {
                (
                    t,
                    t.name(),
                    t.as_loc(),
                    t.as_sym(),
                    t.is_apple(),
                    t.is_windows(),
                    t.can_sel(),
                )
            })
            .collect();
        assert_eq!(
            rows,
            vec![
                (
                    TargetKind::Amd64Sysv,
                    "amd64_sysv",
                    ".L",
                    "",
                    false,
                    false,
                    true
                ),
                (
                    TargetKind::Amd64Apple,
                    "amd64_apple",
                    "L",
                    "_",
                    true,
                    false,
                    true
                ),
                (
                    TargetKind::Amd64Win,
                    "amd64_win",
                    "L",
                    "",
                    false,
                    true,
                    true
                ),
                (TargetKind::Arm64, "arm64", ".L", "", false, false, false),
                (
                    TargetKind::Arm64Apple,
                    "arm64_apple",
                    "L",
                    "_",
                    true,
                    false,
                    false
                ),
                (TargetKind::Rv64, "rv64", ".L", "", false, false, false),
            ]
        );

        let roundtripped: Vec<TargetKind> = TargetKind::ALL
            .into_iter()
            .map(|t| TargetKind::from_str(t.name()).unwrap())
            .collect();
        assert_eq!(roundtripped, TargetKind::ALL.to_vec());
        assert_eq!(
            TargetKind::from_str("mips64").unwrap_err().to_string(),
            "invalid IR input in 'target': unknown target 'mips64'"
        );
    }

    #[test]
    fn compile_error_and_parse_error_kind_formatting() {
        let kinds: Vec<(ParseErrorKind, &str)> = vec![
            (
                ParseErrorKind::UnterminatedString,
                "unterminated string literal",
            ),
            (ParseErrorKind::InvalidChar('!'), "unexpected character '!'"),
            (
                ParseErrorKind::InvalidFloatLiteral("s_bad".into()),
                "invalid floating-point literal 's_bad'",
            ),
            (
                ParseErrorKind::UnknownKeyword("bogus".into()),
                "unknown keyword 'bogus'",
            ),
            (
                ParseErrorKind::UnexpectedToken {
                    expected: "'{'".into(),
                    found: "'}'".into(),
                },
                "expected '{', found '}'",
            ),
            (ParseErrorKind::EmptyFunction, "empty function body"),
            (ParseErrorKind::MissingJump, "missing block terminator jump"),
            (
                ParseErrorKind::PhiInStartBlock,
                "phi instruction not allowed in start block",
            ),
            (
                ParseErrorKind::UnexpectedPhi,
                "unexpected phi instruction after non-phi instruction",
            ),
            (
                ParseErrorKind::DuplicateLabel("loop".into()),
                "multiple definitions of block '@loop'",
            ),
            (
                ParseErrorKind::JumpToStartBlock,
                "invalid jump to start block",
            ),
            (
                ParseErrorKind::TypeSizeOverflow {
                    type_name: "big".into(),
                },
                "aggregate type ':big' size overflows u64",
            ),
            (ParseErrorKind::InvalidAlignment, "invalid alignment"),
            (
                ParseErrorKind::InvalidBlitSize,
                "invalid blit size (must be constant in 0..=0x0fff_ffff)",
            ),
            (
                ParseErrorKind::InvalidDbgloc,
                "invalid dbgloc coordinate (must be constant in 0..=0x1fff_ffff)",
            ),
            (
                ParseErrorKind::InvalidArity {
                    op: "add",
                    expected: "2",
                    found: 1,
                },
                "invalid operand count for 'add': expected 2, found 1",
            ),
            (
                ParseErrorKind::InvalidDataOffset,
                "invalid data symbol offset expression",
            ),
            (
                ParseErrorKind::ReturnInVoidFunction,
                "return value not allowed in void function",
            ),
            (
                ParseErrorKind::Other("custom detail".into()),
                "custom detail",
            ),
        ];
        assert_eq!(kinds.len(), 19);
        let actual_kind_msgs: Vec<String> = kinds.iter().map(|(k, _)| k.to_string()).collect();
        let expected_kind_msgs: Vec<String> = kinds.iter().map(|(_, s)| (*s).to_owned()).collect();
        assert_eq!(actual_kind_msgs, expected_kind_msgs);

        let io_err = CompileError::from(std::io::Error::new(
            std::io::ErrorKind::NotFound,
            "missing file",
        ));
        let errors: Vec<(CompileError, &str)> = vec![
            (
                CompileError::Parse {
                    filename: "a.ssa".into(),
                    line: 3,
                    span: 10..15,
                    kind: ParseErrorKind::MissingJump,
                },
                "a.ssa:3: parse error: missing block terminator jump",
            ),
            (
                CompileError::Type {
                    filename: "b.ssa".into(),
                    line: 9,
                    message: "class mismatch".into(),
                },
                "b.ssa:9: type error: class mismatch",
            ),
            (
                CompileError::UnsupportedTargetFeature {
                    target: "amd64_win",
                    feature: "thread-local storage".into(),
                },
                "unsupported feature on target 'amd64_win': thread-local storage",
            ),
            (
                CompileError::InvalidInput {
                    context: "ssa".into(),
                    message: "violates ssa invariant".into(),
                },
                "invalid IR input in 'ssa': violates ssa invariant",
            ),
            (io_err, "I/O error: missing file"),
            (
                CompileError::Internal {
                    pass: "rega",
                    message: "no more regs".into(),
                },
                "internal compiler error in rega: no more regs",
            ),
        ];
        assert_eq!(errors.len(), 6);
        let actual_err_msgs: Vec<String> = errors.iter().map(|(e, _)| e.to_string()).collect();
        let expected_err_msgs: Vec<String> = errors.iter().map(|(_, s)| (*s).to_owned()).collect();
        assert_eq!(actual_err_msgs, expected_err_msgs);
    }
}
