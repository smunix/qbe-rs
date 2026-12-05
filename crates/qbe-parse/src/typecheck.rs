//! Function-level IR type checker mirroring C QBE `typecheck()` with unbounded phi predecessors.

use qbe_ir::{BitSet, BlkId, Cls, CompileError, Fn, Idx, JmpKind, Ref, SecondaryMap};

use crate::lexer::line_for_offset;

/// Per-block byte-offset map enabling lazy exact line numbers on `CompileError::Type`.
#[derive(Clone, Debug, Default)]
pub struct FnLineMap {
    pub fn_offset: usize,
    pub blk_offsets: SecondaryMap<BlkId, Option<usize>>,
    pub phi_offsets: SecondaryMap<BlkId, Vec<usize>>,
    pub ins_offsets: SecondaryMap<BlkId, Vec<usize>>,
    pub jmp_offsets: SecondaryMap<BlkId, Option<usize>>,
}

impl FnLineMap {
    pub fn new(fn_offset: usize) -> Self {
        Self {
            fn_offset,
            blk_offsets: SecondaryMap::new(),
            phi_offsets: SecondaryMap::new(),
            ins_offsets: SecondaryMap::new(),
            jmp_offsets: SecondaryMap::new(),
        }
    }

    fn phi_offset(&self, bid: BlkId, idx: usize) -> usize {
        self.phi_offsets
            .get(bid)
            .and_then(|offsets| offsets.get(idx).copied())
            .or_else(|| self.blk_offsets.get(bid).copied().flatten())
            .unwrap_or(self.fn_offset)
    }

    fn ins_offset(&self, bid: BlkId, idx: usize) -> usize {
        self.ins_offsets
            .get(bid)
            .and_then(|offsets| offsets.get(idx).copied())
            .or_else(|| self.blk_offsets.get(bid).copied().flatten())
            .unwrap_or(self.fn_offset)
    }

    fn jmp_offset(&self, bid: BlkId) -> usize {
        self.jmp_offsets
            .get(bid)
            .copied()
            .flatten()
            .or_else(|| self.blk_offsets.get(bid).copied().flatten())
            .unwrap_or(self.fn_offset)
    }
}

#[inline]
fn use_check(r: Ref, expected: Cls, fn_: &Fn) -> bool {
    match r {
        Ref::Tmp(tid) => {
            let actual = fn_.tmps[tid].cls;
            actual == expected || (actual == Cls::Kl && expected == Cls::Kw)
        }
        _ => true,
    }
}

#[inline]
fn ref_tmp_name(r: Ref, fn_: &Fn) -> &str {
    match r {
        Ref::Tmp(tid) => &fn_.tmps[tid].name,
        _ => "",
    }
}

#[inline]
fn ord_name(operand_idx: usize) -> &'static str {
    if operand_idx == 1 { "second" } else { "first" }
}

fn type_err(src: &str, filename: &str, offset: usize, message: String) -> CompileError {
    CompileError::Type {
        filename: filename.to_string(),
        line: line_for_offset(src, offset),
        message,
    }
}

/// Validates temporary classes, 1-to-1 phi predecessor coverage, instruction operands, and jump targets.
pub fn typecheck_fn(
    fn_: &mut Fn,
    src: &str,
    filename: &str,
    lines: &FnLineMap,
) -> Result<(), CompileError> {
    let nblk = fn_.blks.len();
    let defined_blks: Vec<BlkId> = fn_
        .blks
        .iter_enumerated()
        .filter(|(_, blk)| blk.jmp.kind != JmpKind::None)
        .map(|(bid, _)| bid)
        .collect();

    let mut preds: SecondaryMap<BlkId, Vec<BlkId>> = SecondaryMap::with_len_default(nblk);
    defined_blks.iter().copied().for_each(|bid| {
        let blk = &fn_.blks[bid];
        if let Some(s1) = blk.s1 {
            preds[s1].push(bid);
        }
        if let Some(s2) = blk.s2 {
            preds[s2].push(bid);
        }
    });

    let (blks, tmps) = (&fn_.blks, &mut fn_.tmps);
    defined_blks.iter().copied().try_for_each(|bid| {
        blks[bid]
            .phis
            .iter()
            .enumerate()
            .try_for_each(|(p_idx, phi)| {
                if let Ref::Tmp(tid) = phi.to
                    && tmps[tid].cls.merge(phi.cls.as_cls()).is_err()
                {
                    return Err(type_err(
                        src,
                        filename,
                        lines.phi_offset(bid, p_idx),
                        format!(
                            "temporary %{} is assigned with multiple types",
                            tmps[tid].name
                        ),
                    ));
                }
                Ok(())
            })?;

        blks[bid]
            .ins
            .iter()
            .enumerate()
            .try_for_each(|(i_idx, ins)| {
                if let Ref::Tmp(tid) = ins.to
                    && tmps[tid].cls.merge(ins.cls.as_cls()).is_err()
                {
                    return Err(type_err(
                        src,
                        filename,
                        lines.ins_offset(bid, i_idx),
                        format!(
                            "temporary %{} is assigned with multiple types",
                            tmps[tid].name
                        ),
                    ));
                }
                Ok(())
            })
    })?;

    let mut pb = BitSet::new(nblk);
    let mut ppb = BitSet::new(nblk);

    defined_blks.iter().copied().try_for_each(|bid| {
        let blk = &fn_.blks[bid];

        if !blk.phis.is_empty() {
            pb.clear_all();
            preds[bid].iter().for_each(|&pred| pb.set(pred.index()));

            blk.phis.iter().enumerate().try_for_each(|(p_idx, phi)| {
                let offset = lines.phi_offset(bid, p_idx);
                let tid = phi.to.as_tmp().ok_or_else(|| {
                    type_err(
                        src,
                        filename,
                        offset,
                        "phi destination must be a temporary".into(),
                    )
                })?;
                let k = fn_.tmps[tid].cls;
                let tname = &fn_.tmps[tid].name;

                ppb.clear_all();
                phi.args.iter().try_for_each(|&(pred, arg)| {
                    if ppb.contains(pred.index()) {
                        return Err(type_err(
                            src,
                            filename,
                            offset,
                            format!(
                                "multiple entries for @{} in phi %{tname}",
                                fn_.blks[pred].name
                            ),
                        ));
                    }
                    if !use_check(arg, k, fn_) {
                        return Err(type_err(
                            src,
                            filename,
                            offset,
                            format!(
                                "invalid type for operand %{} in phi %{tname}",
                                ref_tmp_name(arg, fn_)
                            ),
                        ));
                    }
                    ppb.set(pred.index());
                    Ok(())
                })?;

                if pb != ppb {
                    return Err(type_err(
                        src,
                        filename,
                        offset,
                        format!("predecessors not matched in phi %{tname}"),
                    ));
                }
                Ok(())
            })?;
        }

        blk.ins.iter().enumerate().try_for_each(|(i_idx, ins)| {
            let offset = lines.ins_offset(bid, i_idx);
            [0usize, 1].into_iter().try_for_each(|n| {
                let k = ins.arg_cls(n);
                let r = ins.arg[n];
                if k == Cls::Ke {
                    return Err(type_err(
                        src,
                        filename,
                        offset,
                        format!("invalid instruction type in {}", ins.op.name()),
                    ));
                }
                if matches!(r, Ref::Type(_)) {
                    return Ok(());
                }
                if r != Ref::None && k == Cls::Kx {
                    return Err(type_err(
                        src,
                        filename,
                        offset,
                        format!("no {} operand expected in {}", ord_name(n), ins.op.name()),
                    ));
                }
                if r == Ref::None && k != Cls::Kx {
                    return Err(type_err(
                        src,
                        filename,
                        offset,
                        format!("missing {} operand in {}", ord_name(n), ins.op.name()),
                    ));
                }
                if !use_check(r, k, fn_) {
                    return Err(type_err(
                        src,
                        filename,
                        offset,
                        format!(
                            "invalid type for {} operand %{} in {}",
                            ord_name(n),
                            ref_tmp_name(r, fn_),
                            ins.op.name()
                        ),
                    ));
                }
                Ok(())
            })
        })?;

        let joffset = lines.jmp_offset(bid);
        let r = blk.jmp.arg;
        if blk.jmp.kind.is_ret() && blk.jmp.kind != JmpKind::Ret0 {
            let expected = match blk.jmp.kind {
                JmpKind::Retc => Cls::Kl,
                JmpKind::Retsb
                | JmpKind::Retub
                | JmpKind::Retsh
                | JmpKind::Retuh
                | JmpKind::Retw => Cls::Kw,
                JmpKind::Retl => Cls::Kl,
                JmpKind::Rets => Cls::Ks,
                JmpKind::Retd => Cls::Kd,
                _ => Cls::Kx,
            };
            if !use_check(r, expected, fn_) {
                return Err(type_err(
                    src,
                    filename,
                    joffset,
                    format!(
                        "invalid type for jump argument %{} in block @{}",
                        ref_tmp_name(r, fn_),
                        blk.name
                    ),
                ));
            }
        }
        if blk.jmp.kind == JmpKind::Jnz && !use_check(r, Cls::Kw, fn_) {
            return Err(type_err(
                src,
                filename,
                joffset,
                format!(
                    "invalid type for jump argument %{} in block @{}",
                    ref_tmp_name(r, fn_),
                    blk.name
                ),
            ));
        }

        [blk.s1, blk.s2]
            .into_iter()
            .flatten()
            .try_for_each(|target| {
                if fn_.blks[target].jmp.kind == JmpKind::None {
                    Err(type_err(
                        src,
                        filename,
                        joffset,
                        format!("block @{} is used undefined", fn_.blks[target].name),
                    ))
                } else {
                    Ok(())
                }
            })
    })
}
