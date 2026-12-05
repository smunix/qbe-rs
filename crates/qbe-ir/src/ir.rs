//! Core IR entities (`Fn`, `Blk`, `Phi`, `Ins`, `Jmp`, `Con`, `Ref`), `InsBuf`, and `igroup`.

use std::ops::{Index, IndexMut, Range};

use crate::align::Align;
use crate::arena::{BlkId, ConId, Idx, IndexVec, MemId, SymId, TMP0, TmpId, TypId};
use crate::jmp::JmpKind;
use crate::op::{Cls, Op, ValCls};
use crate::target_spec::RegInfo;
use crate::typ::Typ;

/// Compact operand reference matching C QBE `Ref` categories.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, Default)]
pub enum Ref {
    #[default]
    None,
    Tmp(TmpId),
    Con(ConId),
    Int(i32),
    Type(TypId),
    Slot(i32),
    Call(u32),
    Mem(MemId),
}

impl Ref {
    pub const UNDEF: Self = Self::Con(ConId(0));
    pub const CON_Z: Self = Self::Con(ConId(1));

    #[inline]
    pub const fn is_none(self) -> bool {
        matches!(self, Self::None)
    }

    #[inline]
    pub const fn is_reg(self) -> bool {
        matches!(self, Self::Tmp(TmpId(id)) if id < TMP0)
    }

    #[inline]
    pub const fn as_tmp(self) -> Option<TmpId> {
        match self {
            Self::Tmp(id) => Some(id),
            _ => None,
        }
    }

    #[inline]
    pub const fn as_con(self) -> Option<ConId> {
        match self {
            Self::Con(id) => Some(id),
            _ => None,
        }
    }

    #[inline]
    pub const fn as_slot(self) -> Option<i32> {
        match self {
            Self::Slot(s) => Some(s),
            _ => None,
        }
    }

    #[inline]
    pub const fn as_mem(self) -> Option<MemId> {
        match self {
            Self::Mem(id) => Some(id),
            _ => None,
        }
    }

    #[inline]
    pub const fn as_int(self) -> Option<i32> {
        match self {
            Self::Int(v) => Some(v),
            _ => None,
        }
    }

    #[inline]
    pub const fn as_type(self) -> Option<TypId> {
        match self {
            Self::Type(id) => Some(id),
            _ => None,
        }
    }

    #[inline]
    pub const fn as_call(self) -> Option<u32> {
        match self {
            Self::Call(v) => Some(v),
            _ => None,
        }
    }
}

/// Discriminator preventing integer and floating-point bit patterns from aliasing in `Fn::new_con`.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, Default)]
pub enum FloatKind {
    #[default]
    Int,
    Single,
    Double,
}

/// Linkage addressing mode for a symbol reference.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, Default)]
#[repr(u8)]
pub enum SymKind {
    #[default]
    Glo = 0,
    Thr = 1,
    Ext = 2,
    ExtThr = 3,
}

impl SymKind {
    #[inline]
    pub const fn is_ext(self) -> bool {
        matches!(self, Self::Ext | Self::ExtThr)
    }

    #[inline]
    pub const fn is_thr(self) -> bool {
        matches!(self, Self::Thr | Self::ExtThr)
    }
}

/// Interned symbol reference paired with its addressing kind.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, Default)]
pub struct Sym {
    pub kind: SymKind,
    pub id: SymId,
}

/// Constant value stored in `Fn.cons` or `Addr.offset`.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, Default)]
pub enum Con {
    #[default]
    Undef,
    Bits {
        bits: u64,
        flt: FloatKind,
    },
    Addr {
        sym: Sym,
        offset: i64,
    },
}

impl Con {
    #[inline]
    pub const fn int(val: i64) -> Self {
        Self::Bits {
            bits: val as u64,
            flt: FloatKind::Int,
        }
    }

    #[inline]
    pub fn single(val: f32) -> Self {
        Self::Bits {
            bits: val.to_bits() as u64,
            flt: FloatKind::Single,
        }
    }

    #[inline]
    pub fn double(val: f64) -> Self {
        Self::Bits {
            bits: val.to_bits(),
            flt: FloatKind::Double,
        }
    }

    #[inline]
    pub const fn addr(sym: Sym, offset: i64) -> Self {
        Self::Addr { sym, offset }
    }

    #[inline]
    pub const fn as_i64(self) -> Option<i64> {
        match self {
            Self::Bits { bits, .. } => Some(bits as i64),
            _ => None,
        }
    }

    #[inline]
    pub fn as_f32(self) -> Option<f32> {
        match self {
            Self::Bits { bits, .. } => Some(f32::from_bits(bits as u32)),
            _ => None,
        }
    }

    #[inline]
    pub fn as_f64(self) -> Option<f64> {
        match self {
            Self::Bits { bits, .. } => Some(f64::from_bits(bits)),
            _ => None,
        }
    }

    /// Accumulates `other * scale` into `self`, returning `false` on scaled or dual symbol addresses.
    pub fn add_con(&mut self, other: &Con, scale: i64) -> bool {
        match (*self, *other) {
            (_, Self::Undef) => true,
            (_, Self::Addr { .. }) if scale != 1 => false,
            (Self::Addr { .. }, Self::Addr { .. }) => false,
            (Self::Undef, Self::Addr { sym, offset }) => {
                *self = Self::Addr { sym, offset };
                true
            }
            (Self::Bits { bits, .. }, Self::Addr { sym, offset }) => {
                *self = Self::Addr {
                    sym,
                    offset: (bits as i64).wrapping_add(offset),
                };
                true
            }
            (Self::Undef, Self::Bits { bits, flt }) => {
                *self = Self::Bits {
                    bits: (bits as i64).wrapping_mul(scale) as u64,
                    flt: if scale == 1 { flt } else { FloatKind::Int },
                };
                true
            }
            (Self::Bits { bits: b0, flt }, Self::Bits { bits: b1, .. }) => {
                let scaled = (b1 as i64).wrapping_mul(scale);
                *self = Self::Bits {
                    bits: (b0 as i64).wrapping_add(scaled) as u64,
                    flt,
                };
                true
            }
            (Self::Addr { sym, offset }, Self::Bits { bits, .. }) => {
                let scaled = (bits as i64).wrapping_mul(scale);
                *self = Self::Addr {
                    sym,
                    offset: offset.wrapping_add(scaled),
                };
                true
            }
        }
    }
}

/// Addressing mode operand stored in `Fn.mems` (primarily used by `amd64`).
#[derive(Copy, Clone, Eq, PartialEq, Debug, Default)]
pub struct Addr {
    pub offset: Con,
    pub base: Ref,
    pub index: Ref,
    pub scale: u8,
}

/// Known sign/zero-extension width of a temporary, ordered to match load/ext opcodes.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Default)]
#[repr(u8)]
pub enum Width {
    #[default]
    Full = 0,
    Sb = 1,
    Ub = 2,
    Sh = 3,
    Uh = 4,
    Sw = 5,
    Uw = 6,
}

/// Register-allocation preference and avoidance mask for a temporary.
#[derive(Copy, Clone, Eq, PartialEq, Debug, Default)]
pub struct RegHint {
    pub reg: Option<u8>,
    pub weight: i32,
    pub avoid: u64,
}

/// Durable temporary metadata (pass-scoped state lives in `analysis` side tables).
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct Tmp {
    pub name: String,
    pub cls: Cls,
    pub slot: Option<i32>,
    pub width: Width,
    pub phi_cls: TmpId,
    pub hint: RegHint,
    pub cost: u32,
}

impl Tmp {
    #[inline]
    pub fn new(name: impl Into<String>, cls: Cls) -> Self {
        Self {
            name: name.into(),
            cls,
            slot: None,
            width: Width::Full,
            phi_cls: TmpId(0),
            hint: RegHint::default(),
            cost: 0,
        }
    }
}

/// Single three-address IR instruction.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct Ins {
    pub op: Op,
    pub cls: ValCls,
    pub to: Ref,
    pub arg: [Ref; 2],
}

impl Ins {
    #[inline]
    pub const fn new(op: Op, cls: ValCls, to: Ref, arg0: Ref, arg1: Ref) -> Self {
        Self {
            op,
            cls,
            to,
            arg: [arg0, arg1],
        }
    }

    #[inline]
    pub const fn nop() -> Self {
        Self::new(Op::Nop, ValCls::Kw, Ref::None, Ref::None, Ref::None)
    }

    #[inline]
    pub fn arg_cls(&self, operand_idx: usize) -> Cls {
        self.op.arg_cls(operand_idx, self.cls)
    }

    #[inline]
    pub const fn load_size(&self) -> Option<u8> {
        self.op.load_size(self.cls)
    }

    #[inline]
    pub const fn store_size(&self) -> Option<u8> {
        self.op.store_size()
    }
}

/// SSA phi node with unbounded dynamic predecessor pairs.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct Phi {
    pub to: Ref,
    pub cls: ValCls,
    pub args: Vec<(BlkId, Ref)>,
}

impl Phi {
    #[inline]
    pub fn is_dead(&self) -> bool {
        self.to == Ref::None || self.args.is_empty()
    }

    #[inline]
    pub fn arg_for(&self, pred: BlkId) -> Option<Ref> {
        self.args
            .iter()
            .find(|&&(bid, _)| bid == pred)
            .map(|&(_, r)| r)
    }
}

/// Basic-block terminator jump instruction.
#[derive(Copy, Clone, Eq, PartialEq, Debug, Default)]
pub struct Jmp {
    pub kind: JmpKind,
    pub arg: Ref,
}

impl Jmp {
    #[inline]
    pub const fn new(kind: JmpKind, arg: Ref) -> Self {
        Self { kind, arg }
    }
}

/// Basic block holding durable CFG and instruction state.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct Blk {
    pub name: String,
    pub phis: Vec<Phi>,
    pub ins: Vec<Ins>,
    pub jmp: Jmp,
    pub s1: Option<BlkId>,
    pub s2: Option<BlkId>,
    pub rpo_id: Option<u32>,
}

impl Blk {
    #[inline]
    pub fn new(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            phis: Vec::new(),
            ins: Vec::new(),
            jmp: Jmp::default(),
            s1: None,
            s2: None,
            rpo_id: None,
        }
    }
}

/// Symbol linkage and section placement attributes.
#[derive(Clone, Eq, PartialEq, Debug, Default)]
pub struct Lnk {
    pub export: bool,
    pub thread: bool,
    pub common: bool,
    pub align: Option<Align>,
    pub sec: Option<String>,
    pub sec_flags: Option<String>,
}

/// Scalar storage width for `DataItem` entries.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub enum DataWidth {
    Byte,
    Half,
    Word,
    Long,
}

impl DataWidth {
    #[inline]
    pub const fn asm_decl(self) -> &'static str {
        match self {
            Self::Byte => "\t.byte",
            Self::Half => "\t.short",
            Self::Word => "\t.int",
            Self::Long => "\t.quad",
        }
    }

    #[inline]
    pub const fn mask(self) -> i64 {
        match self {
            Self::Byte => 0xff,
            Self::Half => 0xffff,
            Self::Word => 0xffff_ffff,
            Self::Long => -1,
        }
    }
}

/// Single initializer element inside a `DataDef`.
#[derive(Clone, Eq, PartialEq, Debug)]
pub enum DataItem {
    Zero(u64),
    Int {
        width: DataWidth,
        val: i64,
    },
    Str(String),
    SymRef {
        width: DataWidth,
        name: String,
        offset: i64,
    },
}

/// Top-level global data definition.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct DataDef {
    pub name: String,
    pub lnk: Lnk,
    pub items: Vec<DataItem>,
}

/// Top-level translation-unit item preserving source interleaving.
#[derive(Clone, Eq, PartialEq, Debug)]
pub enum ModuleItem {
    DbgFile(String),
    Data(DataDef),
    Func(Fn),
}

/// Parsed translation unit with file-scoped aggregate types.
#[derive(Clone, Eq, PartialEq, Debug, Default)]
pub struct Module {
    pub filename: String,
    pub types: IndexVec<TypId, Typ>,
    pub items: Vec<ModuleItem>,
}

/// Function IR with disjoint public arenas for borrow-checker-friendly split borrows.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct Fn {
    pub name: String,
    pub lnk: Lnk,
    pub start: BlkId,
    pub blks: IndexVec<BlkId, Blk>,
    pub tmps: IndexVec<TmpId, Tmp>,
    pub cons: IndexVec<ConId, Con>,
    pub mems: IndexVec<MemId, Addr>,
    pub rpo: Vec<BlkId>,
    pub retty: Option<TypId>,
    pub retr: Ref,
    pub reg: u64,
    pub slot: i32,
    pub salign: Align,
    pub next_tmp_seq: u32,
    pub vararg: bool,
    pub dynalloc: bool,
    pub leaf: bool,
    pub regs_bound: bool,
}

impl Fn {
    /// Creates a new function seeded with `0..TMP0` unbound register slots and `UNDEF`/`CON_Z` constants.
    pub fn new(name: impl Into<String>, lnk: Lnk) -> Self {
        let tmps: IndexVec<TmpId, Tmp> = (0..TMP0).map(|_| Tmp::new("", Cls::Kx)).collect();
        let cons = IndexVec::from_vec(vec![
            Con::Bits {
                bits: 0xdead_dead,
                flt: FloatKind::Int,
            },
            Con::Bits {
                bits: 0,
                flt: FloatKind::Int,
            },
        ]);
        Self {
            name: name.into(),
            lnk,
            start: BlkId(0),
            blks: IndexVec::new(),
            tmps,
            cons,
            mems: IndexVec::new(),
            rpo: Vec::new(),
            retty: None,
            retr: Ref::None,
            reg: 0,
            slot: 0,
            salign: Align::BYTE,
            next_tmp_seq: 0,
            vararg: false,
            dynalloc: false,
            leaf: true,
            regs_bound: false,
        }
    }

    /// Allocates a new virtual temporary with a deterministic per-function suffix counter.
    pub fn new_tmp(&mut self, prefix: Option<&str>, cls: Cls) -> TmpId {
        let name = prefix
            .map(|prfx| {
                self.next_tmp_seq = self.next_tmp_seq.wrapping_add(1);
                format!("{prfx}.{}", self.next_tmp_seq)
            })
            .unwrap_or_default();
        self.tmps.push(Tmp::new(name, cls))
    }

    /// Deduplicates a constant starting at `ConId(1)` so `ConId(0)` (`UNDEF`) is never aliased.
    pub fn new_con(&mut self, c: Con) -> ConId {
        if let Some(rel) = self
            .cons
            .as_slice()
            .get(1..)
            .and_then(|slice| slice.iter().position(|existing| *existing == c))
        {
            return ConId::from_index(rel + 1);
        }
        self.cons.push(c)
    }

    #[inline]
    pub fn get_con(&mut self, val: i64) -> ConId {
        self.new_con(Con::int(val))
    }

    #[inline]
    pub fn is_con_bits(&self, r: Ref) -> Option<i64> {
        let cid = r.as_con()?;
        self.cons[cid].as_i64()
    }

    #[inline]
    pub fn add_con(c0: &mut Con, c1: &Con, scale: i64) -> bool {
        c0.add_con(c1, scale)
    }

    /// Binds `tmps[0..TMP0]` classes (`Kd` for FP regs, `Kl` otherwise) for a concrete target.
    pub fn bind_target_regs(&mut self, reg_info: RegInfo) {
        let fpr_start = reg_info.fpr0 as usize;
        let fpr_end = fpr_start + (reg_info.nfpr as usize);
        self.tmps
            .as_mut_slice()
            .iter_mut()
            .take(TMP0 as usize)
            .enumerate()
            .for_each(|(idx, tmp)| {
                tmp.cls = if (fpr_start..fpr_end).contains(&idx) {
                    Cls::Kd
                } else {
                    Cls::Kl
                };
            });
        self.regs_bound = true;
    }
}

/// Reverse-emitting instruction buffer whose index handles remain stable across `emit` calls.
#[derive(Clone, Eq, PartialEq, Debug, Default)]
pub struct InsBuf(Vec<Ins>);

impl InsBuf {
    #[inline]
    pub const fn new() -> Self {
        Self(Vec::new())
    }

    #[inline]
    pub fn with_capacity(cap: usize) -> Self {
        Self(Vec::with_capacity(cap))
    }

    #[inline]
    pub fn emit(&mut self, ins: Ins) {
        self.0.push(ins);
    }

    /// Pushes `ins` and returns its stable reverse-buffer index for later in-place patching.
    #[inline]
    pub fn emit_idx(&mut self, ins: Ins) -> usize {
        let idx = self.0.len();
        self.0.push(ins);
        idx
    }

    #[inline]
    pub fn pop(&mut self) -> Option<Ins> {
        self.0.pop()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Reverses the buffer into forward execution order.
    #[inline]
    pub fn finish(mut self) -> Vec<Ins> {
        self.0.reverse();
        self.0
    }
}

impl Index<usize> for InsBuf {
    type Output = Ins;

    #[inline]
    fn index(&self, index: usize) -> &Self::Output {
        &self.0[index]
    }
}

impl IndexMut<usize> for InsBuf {
    #[inline]
    fn index_mut(&mut self, index: usize) -> &mut Self::Output {
        &mut self.0[index]
    }
}

/// Returns the half-open slice range of the atomic instruction group containing `ins[idx]`.
pub fn igroup(ins: &[Ins], idx: usize) -> Range<usize> {
    match ins[idx].op {
        Op::Blit0 => idx..(idx + 2).min(ins.len()),
        Op::Blit1 => idx.saturating_sub(1)..(idx + 1),
        op if op.is_par() => {
            let start = ins[..idx]
                .iter()
                .rposition(|x| !x.op.is_par())
                .map_or(0, |p| p + 1);
            let end = ins[idx..]
                .iter()
                .position(|x| !x.op.is_par())
                .map_or(ins.len(), |p| idx + p);
            start..end
        }
        op if op == Op::Call || op.is_arg() => {
            let start = ins[..idx]
                .iter()
                .rposition(|x| !x.op.is_arg())
                .map_or(0, |p| p + 1);
            let end = ins[idx..]
                .iter()
                .position(|x| x.op == Op::Call)
                .map_or(ins.len(), |p| idx + p + 1);
            start..end
        }
        Op::Sel0 => {
            let end = ins[idx + 1..]
                .iter()
                .position(|x| x.op != Op::Sel1)
                .map_or(ins.len(), |p| idx + 1 + p);
            idx..end
        }
        Op::Sel1 => {
            let first_sel1 = ins[..idx]
                .iter()
                .rposition(|x| x.op != Op::Sel1)
                .map_or(0, |p| p + 1);
            let start = if first_sel1 > 0 && ins[first_sel1 - 1].op == Op::Sel0 {
                first_sel1 - 1
            } else {
                first_sel1
            };
            let end = ins[idx + 1..]
                .iter()
                .position(|x| x.op != Op::Sel1)
                .map_or(ins.len(), |p| idx + 1 + p);
            start..end
        }
        _ => idx..(idx + 1),
    }
}
