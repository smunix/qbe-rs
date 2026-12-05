//! Epoch-scoped analysis artifacts replacing overloaded C QBE block/temp fields.

use crate::arena::{BlkId, InsIdx, PhiIdx, SecondaryMap, TMP0, TmpId};
use crate::bitset::BitSet;
use crate::ir::{Ref, Sym};

/// Location referencing a temporary inside an active `UseInfo` epoch.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub enum UseSite {
    Phi(BlkId, PhiIdx),
    Ins(BlkId, InsIdx),
    Jmp(BlkId),
}

/// Definition and use-list summary for a single temporary.
#[derive(Clone, Eq, PartialEq, Debug, Default)]
pub struct TmpUses {
    pub def: Option<(BlkId, InsIdx)>,
    pub def_blk: Option<BlkId>,
    pub ndef: u32,
    pub nuse: i32,
    pub uses: Vec<UseSite>,
}

impl TmpUses {
    /// Default counts seeded for temporaries allocated after `filluse` (matches `util.c:newtmp`).
    #[inline]
    pub const fn post_filluse_seed() -> Self {
        Self {
            def: None,
            def_blk: None,
            ndef: 1,
            nuse: 1,
            uses: Vec::new(),
        }
    }
}

/// Def/use side table that auto-grows cleanly for temporaries allocated after `filluse`.
#[derive(Clone, Eq, PartialEq, Debug, Default)]
pub struct UseInfo {
    pub tmps: SecondaryMap<TmpId, TmpUses>,
}

impl UseInfo {
    #[inline]
    pub const fn new() -> Self {
        Self {
            tmps: SecondaryMap::new(),
        }
    }

    #[inline]
    pub fn with_len(ntmp: usize) -> Self {
        Self {
            tmps: SecondaryMap::with_len_default(ntmp),
        }
    }

    #[inline]
    pub fn chuse(&mut self, r: Ref, delta: i32) {
        if let Ref::Tmp(tmp) = r {
            let entry = self.tmps.ensure_with(tmp, TmpUses::post_filluse_seed);
            entry.nuse += delta;
        }
    }

    #[inline]
    pub fn add_use(&mut self, tmp: TmpId, site: UseSite) {
        if tmp.as_u32() < TMP0 {
            return;
        }
        let entry = self.tmps.ensure_with(tmp, TmpUses::default);
        entry.nuse += 1;
        entry.uses.push(site);
    }

    #[inline]
    pub fn nuse(&self, tmp: TmpId) -> i32 {
        self.tmps.get(tmp).map_or(1, |u| u.nuse)
    }

    #[inline]
    pub fn ndef(&self, tmp: TmpId) -> u32 {
        self.tmps.get(tmp).map_or(1, |u| u.ndef)
    }
}

/// Control-flow predecessor lists (`Fn.rpo` and `Blk.rpo_id` own reachable block order).
#[derive(Clone, Eq, PartialEq, Debug, Default)]
pub struct CfgInfo {
    pub preds: SecondaryMap<BlkId, Vec<BlkId>>,
}

/// Dominator tree, depth, and dominance frontiers.
#[derive(Clone, Eq, PartialEq, Debug, Default)]
pub struct DomInfo {
    pub idom: SecondaryMap<BlkId, Option<BlkId>>,
    pub dom_children: SecondaryMap<BlkId, Vec<BlkId>>,
    pub fron: SecondaryMap<BlkId, Vec<BlkId>>,
    pub depth: SecondaryMap<BlkId, u32>,
}

/// Pointer alias classification lattice (`odd` discriminants denote stack-backed locations).
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, Default)]
#[repr(u8)]
pub enum AliasKind {
    #[default]
    Bot = 0,
    Loc = 1,
    Con = 2,
    Esc = 3,
    Sym = 4,
    Unk = 6,
}

impl AliasKind {
    #[inline]
    pub const fn is_stack(self) -> bool {
        ((self as u8) & 1) != 0
    }
}

/// Alias analysis summary for a single temporary.
#[derive(Copy, Clone, Eq, PartialEq, Debug, Default)]
pub struct Alias {
    pub kind: AliasKind,
    pub base: Option<TmpId>,
    pub offset: i64,
    pub sym: Option<Sym>,
    pub loc_size: i32,
    pub loc_mask: u64,
    pub slot: Option<TmpId>,
}

/// Per-temporary alias analysis side table.
#[derive(Clone, Eq, PartialEq, Debug, Default)]
pub struct AliasInfo {
    pub aliases: SecondaryMap<TmpId, Alias>,
}

/// Per-block loop nesting weight (`10^depth`).
#[derive(Clone, Eq, PartialEq, Debug, Default)]
pub struct LoopInfo {
    pub weight: SecondaryMap<BlkId, i32>,
}

/// Pre-spill variable liveness and register-pressure side tables.
#[derive(Clone, Eq, PartialEq, Debug, Default)]
pub struct LiveInfo {
    pub in_: SecondaryMap<BlkId, BitSet>,
    pub out_: SecondaryMap<BlkId, BitSet>,
    /// Rust 2024 reserves `gen`, so the loop-header generated set uses `gen_` alongside `in_`/`out_`.
    pub gen_: SecondaryMap<BlkId, BitSet>,
    pub nlive: SecondaryMap<BlkId, [i32; 2]>,
}

impl LiveInfo {
    /// Consumes pre-spill liveness into post-spill register-boundary live sets.
    #[inline]
    pub fn into_reg_live(self) -> RegLiveInfo {
        RegLiveInfo {
            in_: self.in_,
            out_: self.out_,
        }
    }
}

/// Post-spill register-boundary live sets consumed by value by `rega`.
#[derive(Clone, Eq, PartialEq, Debug, Default)]
pub struct RegLiveInfo {
    pub in_: SecondaryMap<BlkId, BitSet>,
    pub out_: SecondaryMap<BlkId, BitSet>,
}
