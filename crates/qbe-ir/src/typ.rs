//! Run-length encoded aggregate types (`Typ`, `Field`) and bounded ABI field inspection.

use std::ops::Range;

pub use crate::align::Align;
use crate::arena::{IndexVec, TypId};
use crate::error::{CompileError, ParseErrorKind};
use crate::op::Cls;

/// Scalar, padding, or nested aggregate field descriptor.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub enum FieldKind {
    Byte,
    Half,
    Word,
    Long,
    Single,
    Double,
    Pad,
    Typ(TypId),
}

/// Run-length encoded field entry avoiding `O(N)` expansion on large arrays.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub struct Field {
    pub kind: FieldKind,
    pub len: u32,
    pub count: u64,
}

/// Single flattened scalar or padding element yielded by bounded ABI inspection.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub struct FlatField {
    pub kind: FieldKind,
    pub offset: u64,
    pub len: u32,
}

/// Result of ARM64 Homogeneous Floating-point Aggregate (HFA) classification.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub struct Arm64Hfa {
    pub base: Cls,
    pub count: u8,
}

/// Aggregate struct, union, or opaque dark type definition.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct Typ {
    pub name: String,
    pub is_dark: bool,
    pub is_union: bool,
    pub align: Align,
    pub size: u64,
    pub fields: Vec<Vec<Field>>,
}

impl Typ {
    /// Constructs an opaque dark type (`type :name = align A { S }`).
    pub fn dark(name: String, align: Align, size: u64) -> Self {
        Self {
            name,
            is_dark: true,
            is_union: false,
            align,
            size,
            fields: Vec::new(),
        }
    }

    /// Computes checked aggregate layout from raw RLE field arms without expanding counts.
    #[allow(clippy::too_many_arguments)]
    pub fn compute_layout(
        name: String,
        is_union: bool,
        explicit_align: Option<Align>,
        arms: &[Vec<(FieldKind, u64)>],
        types: &IndexVec<TypId, Typ>,
        filename: &str,
        line: usize,
        span: Range<usize>,
    ) -> Result<Self, CompileError> {
        let make_overflow = || CompileError::Parse {
            filename: filename.to_owned(),
            line,
            span: span.clone(),
            kind: ParseErrorKind::TypeSizeOverflow {
                type_name: name.clone(),
            },
        };

        let init_align = explicit_align.unwrap_or(Align::BYTE);
        let (final_align, max_raw_size, fields) = arms.iter().try_fold(
            (init_align, 0u64, Vec::with_capacity(arms.len())),
            |(acc_align, acc_max_sz, mut acc_arms), raw_arm| {
                let (arm_align, arm_sz, arm_fields) = raw_arm.iter().try_fold(
                    (acc_align, 0u64, Vec::with_capacity(raw_arm.len())),
                    |(cur_align, cur_sz, mut out_fields), &(kind, count)| {
                        let (elem_size, elem_align) = match kind {
                            FieldKind::Byte | FieldKind::Pad => (1u64, Align::BYTE),
                            FieldKind::Half => (2u64, Align::ALIGN2),
                            FieldKind::Word | FieldKind::Single => (4u64, Align::ALIGN4),
                            FieldKind::Long | FieldKind::Double => (8u64, Align::ALIGN8),
                            FieldKind::Typ(tid) => (types[tid].size, types[tid].align),
                        };
                        let next_align = cur_align.max(elem_align);
                        let align_bytes = elem_align.bytes();
                        let rem = cur_sz % align_bytes;
                        let pad = if rem == 0 { 0 } else { align_bytes - rem };
                        let aligned_sz = if pad > 0 {
                            if let Ok(pad_u32) = u32::try_from(pad) {
                                out_fields.push(Field {
                                    kind: FieldKind::Pad,
                                    len: pad_u32,
                                    count: 1,
                                });
                            } else {
                                out_fields.push(Field {
                                    kind: FieldKind::Pad,
                                    len: 1,
                                    count: pad,
                                });
                            }
                            cur_sz.checked_add(pad).ok_or_else(make_overflow)?
                        } else {
                            cur_sz
                        };

                        let run_bytes = count.checked_mul(elem_size).ok_or_else(make_overflow)?;
                        let next_sz = aligned_sz
                            .checked_add(run_bytes)
                            .ok_or_else(make_overflow)?;

                        if count > 0 {
                            let len = u32::try_from(elem_size).unwrap_or(u32::MAX);
                            out_fields.push(Field { kind, len, count });
                        }
                        Ok::<_, CompileError>((next_align, next_sz, out_fields))
                    },
                )?;
                acc_arms.push(arm_fields);
                Ok::<_, CompileError>((arm_align, acc_max_sz.max(arm_sz), acc_arms))
            },
        )?;

        let align_bytes = final_align.bytes();
        let rem = max_raw_size % align_bytes;
        let tail_pad = if rem == 0 { 0 } else { align_bytes - rem };
        let size = max_raw_size
            .checked_add(tail_pad)
            .ok_or_else(make_overflow)?;

        Ok(Self {
            name,
            is_dark: false,
            is_union,
            align: final_align,
            size,
            fields,
        })
    }

    /// Lazily iterates flattened fields of `arm` up to `max_bytes`, keeping large RLE types O(1).
    pub fn iter_flat_fields_up_to<'a>(
        &'a self,
        arm: usize,
        max_bytes: u64,
        types: &'a IndexVec<TypId, Typ>,
    ) -> FlatFieldIter<'a> {
        let stack = self
            .fields
            .get(arm)
            .map(|arm_fields| vec![FlatFrame::new(arm_fields, None)])
            .unwrap_or_default();
        FlatFieldIter {
            stack,
            offset: 0,
            max_bytes,
            types,
        }
    }

    /// Direct RLE ARM64 HFA walk (`<= 32` bytes, up to 4 `s`/`d`, preserving empty non-dark HFA).
    pub fn classify_arm64_hfa(&self, types: &IndexVec<TypId, Typ>) -> Option<Arm64Hfa> {
        if self.is_dark || self.size > 32 {
            return None;
        }
        let base = self.walk_arm64_hfa_cls(Cls::Kx, types)?;
        let elem_size = if base.is_wide() { 8u64 } else { 4u64 };
        let hfa_count = self.size / elem_size;
        if hfa_count <= 4 {
            Some(Arm64Hfa {
                base,
                count: hfa_count as u8,
            })
        } else {
            None
        }
    }

    fn walk_arm64_hfa_cls(&self, init: Cls, types: &IndexVec<TypId, Typ>) -> Option<Cls> {
        if self.is_dark {
            return None;
        }
        self.fields.iter().try_fold(init, |arm_cls, arm| {
            arm.iter().try_fold(arm_cls, |cls, field| {
                if field.count == 0 {
                    return Some(cls);
                }
                match field.kind {
                    FieldKind::Single => (cls != Cls::Kd).then_some(Cls::Ks),
                    FieldKind::Double => (cls != Cls::Ks).then_some(Cls::Kd),
                    FieldKind::Typ(tid) => types[tid].walk_arm64_hfa_cls(cls, types),
                    FieldKind::Byte
                    | FieldKind::Half
                    | FieldKind::Word
                    | FieldKind::Long
                    | FieldKind::Pad => None,
                }
            })
        })
    }
}

struct FlatFrame<'a> {
    fields: &'a [Field],
    idx: usize,
    rem_count: u64,
    next_offset: Option<u64>,
}

impl<'a> FlatFrame<'a> {
    fn new(fields: &'a [Field], next_offset: Option<u64>) -> Self {
        let rem_count = fields.first().map_or(0, |f| f.count);
        Self {
            fields,
            idx: 0,
            rem_count,
            next_offset,
        }
    }

    fn advance_field(&mut self) {
        self.idx += 1;
        self.rem_count = self.fields.get(self.idx).map_or(0, |f| f.count);
    }
}

/// Lazy bounded iterator over flattened scalar and padding fields of a `Typ`.
pub struct FlatFieldIter<'a> {
    stack: Vec<FlatFrame<'a>>,
    offset: u64,
    max_bytes: u64,
    types: &'a IndexVec<TypId, Typ>,
}

impl FlatFieldIter<'_> {
    fn step_once(&mut self) -> Option<Option<FlatField>> {
        let Some(frame) = self.stack.last_mut() else {
            return Some(None);
        };

        if self.offset >= self.max_bytes || frame.idx >= frame.fields.len() {
            if let Some(next_offset) = self.stack.pop().and_then(|f| f.next_offset) {
                self.offset = next_offset;
            }
            return None;
        }

        if frame.rem_count == 0 {
            frame.advance_field();
            return None;
        }

        let field = frame.fields[frame.idx];
        match field.kind {
            FieldKind::Typ(tid) => {
                let nested = &self.types[tid];
                if nested.size == 0 {
                    frame.rem_count = 0;
                    frame.advance_field();
                    return None;
                }
                if nested.fields.is_empty() {
                    let run_bytes = frame.rem_count.saturating_mul(nested.size);
                    self.offset = self.offset.saturating_add(run_bytes);
                    frame.rem_count = 0;
                    frame.advance_field();
                    return None;
                }
                frame.rem_count -= 1;
                if frame.rem_count == 0 {
                    frame.advance_field();
                }
                let start_offset = self.offset;
                let end_offset = start_offset.saturating_add(nested.size);
                let last_arm = nested.fields.len() - 1;
                self.stack
                    .extend(
                        nested
                            .fields
                            .iter()
                            .enumerate()
                            .rev()
                            .map(|(arm_idx, arm_fields)| {
                                let next_offset = if arm_idx == last_arm {
                                    end_offset
                                } else {
                                    start_offset
                                };
                                FlatFrame::new(arm_fields, Some(next_offset))
                            }),
                    );
                None
            }
            kind => {
                frame.rem_count -= 1;
                if frame.rem_count == 0 {
                    frame.advance_field();
                }
                let offset = self.offset;
                self.offset = self.offset.saturating_add(u64::from(field.len));
                Some(Some(FlatField {
                    kind,
                    offset,
                    len: field.len,
                }))
            }
        }
    }
}

impl Iterator for FlatFieldIter<'_> {
    type Item = FlatField;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        std::iter::repeat(())
            .find_map(|()| self.step_once())
            .flatten()
    }
}
