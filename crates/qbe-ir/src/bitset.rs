//! Dense 64-bit word-packed bitset for dataflow and register-allocation sets.

use itertools::{EitherOrBoth, Itertools};

/// Growable 64-bit word-backed bitset.
#[derive(Clone, Debug, Default)]
pub struct BitSet {
    words: Vec<u64>,
}

impl BitSet {
    #[inline]
    pub fn new(nbits: usize) -> Self {
        Self {
            words: vec![0u64; nbits.div_ceil(64)],
        }
    }

    #[inline]
    pub const fn empty() -> Self {
        Self { words: Vec::new() }
    }

    #[inline]
    pub fn clear_all(&mut self) {
        self.words.fill(0);
    }

    #[inline]
    pub fn word_count(&self) -> usize {
        self.words.len()
    }

    #[inline]
    pub fn bit_capacity(&self) -> usize {
        self.words.len() * 64
    }

    #[inline]
    pub fn set(&mut self, bit: usize) {
        let word = bit / 64;
        if word >= self.words.len() {
            self.words.resize(word + 1, 0);
        }
        self.words[word] |= 1u64 << (bit % 64);
    }

    #[inline]
    pub fn clear(&mut self, bit: usize) {
        let word = bit / 64;
        if let Some(slot) = self.words.get_mut(word) {
            *slot &= !(1u64 << (bit % 64));
        }
    }

    #[inline]
    pub fn contains(&self, bit: usize) -> bool {
        self.words
            .get(bit / 64)
            .is_some_and(|&w| (w & (1u64 << (bit % 64))) != 0)
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.words.iter().all(|&w| w == 0)
    }

    #[inline]
    pub fn count_ones(&self) -> u32 {
        self.words.iter().map(|w| w.count_ones()).sum()
    }

    #[inline]
    pub fn copy_from(&mut self, other: &Self) {
        self.words.clear();
        self.words.extend_from_slice(&other.words);
    }

    /// Sets every bit present in `other`, returning `true` if `self` changed.
    #[inline]
    pub fn union_with(&mut self, other: &Self) -> bool {
        if other.words.len() > self.words.len() {
            self.words.resize(other.words.len(), 0);
        }
        self.words
            .iter_mut()
            .zip(other.words.iter())
            .fold(false, |changed, (dst, &src)| {
                let prev = *dst;
                *dst |= src;
                changed || (*dst != prev)
            })
    }

    #[inline]
    pub fn intersect_with(&mut self, other: &Self) {
        self.words
            .iter_mut()
            .zip(other.words.iter().copied().chain(std::iter::repeat(0)))
            .for_each(|(dst, src)| *dst &= src);
    }

    #[inline]
    pub fn diff_with(&mut self, other: &Self) {
        self.words
            .iter_mut()
            .zip(other.words.iter())
            .for_each(|(dst, &src)| *dst &= !src);
    }

    #[inline]
    pub fn iter_ones(&self) -> BitSetOnes<'_> {
        BitSetOnes {
            words: &self.words,
            word_idx: 0,
            current: 0,
        }
    }
}

impl PartialEq for BitSet {
    fn eq(&self, other: &Self) -> bool {
        self.words
            .iter()
            .zip_longest(other.words.iter())
            .all(|pair| match pair {
                EitherOrBoth::Both(&a, &b) => a == b,
                EitherOrBoth::Left(&a) | EitherOrBoth::Right(&a) => a == 0,
            })
    }
}

impl Eq for BitSet {}

/// Ascending iterator over set bit indices using `trailing_zeros` and Kernighan's clear.
pub struct BitSetOnes<'a> {
    words: &'a [u64],
    word_idx: usize,
    current: u64,
}

impl Iterator for BitSetOnes<'_> {
    type Item = usize;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if self.current == 0 {
            let (rel_idx, &word) = self.words[self.word_idx..]
                .iter()
                .enumerate()
                .find(|(_, w)| **w != 0)?;
            self.word_idx += rel_idx + 1;
            self.current = word;
        }
        let tz = self.current.trailing_zeros() as usize;
        self.current &= self.current - 1;
        Some((self.word_idx - 1) * 64 + tz)
    }
}
