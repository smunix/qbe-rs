//! Dynamic symbol string interner with zero fixed table cap.

use std::collections::HashMap;

use crate::arena::{IndexVec, SymId};

/// Owned string interner assigning dense `SymId` handles.
#[derive(Clone, Debug, Default)]
pub struct StringInterner {
    map: HashMap<String, SymId>,
    strings: IndexVec<SymId, String>,
}

impl StringInterner {
    #[inline]
    pub fn new() -> Self {
        Self::default()
    }

    #[inline]
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            map: HashMap::with_capacity(capacity),
            strings: IndexVec::with_capacity(capacity),
        }
    }

    pub fn intern(&mut self, s: &str) -> SymId {
        if let Some(&id) = self.map.get(s) {
            return id;
        }
        let owned = s.to_owned();
        let id = self.strings.push(owned.clone());
        self.map.insert(owned, id);
        id
    }

    #[inline]
    pub fn lookup(&self, s: &str) -> Option<SymId> {
        self.map.get(s).copied()
    }

    #[inline]
    pub fn resolve(&self, id: SymId) -> &str {
        self.strings[id].as_str()
    }

    #[inline]
    pub fn get(&self, id: SymId) -> Option<&str> {
        self.strings.get(id).map(String::as_str)
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.strings.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.strings.is_empty()
    }
}
