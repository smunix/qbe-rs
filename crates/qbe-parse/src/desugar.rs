//! AST-to-IR lowering, function-body state machine, and parse-time instruction desugaring.

use std::collections::HashMap;

use chumsky::span::SimpleSpan;
use qbe_ir::{
    Align, BitSet, Blk, BlkId, Cls, CompileError, Con, ConId, DataDef, DataItem, DataWidth,
    FieldKind, Fn, Idx, IndexVec, Ins, Jmp, JmpKind, Lnk, Module, ModuleItem, Op, ParseErrorKind,
    Phi, Ref, StringInterner, Sym, Tmp, TmpId, Typ, TypId, ValCls,
};

use crate::lexer::{Kw, line_for_offset};
use crate::parser::{
    AstAbiTy, AstAssignRhs, AstCallArg, AstDataDef, AstDataSpec, AstDataVal, AstFieldSpec,
    AstFnDef, AstLinkAttr, AstParam, AstRef, AstStmt, AstTopItem, AstTypeBody, AstTypeDef,
    DataRefExpr, Spanned,
};
use crate::typecheck::{FnLineMap, typecheck_fn};

const MAX_BLIT_SIZE: i64 = 0x0fff_ffff;
const MAX_DBGLOC_COORD: i64 = 0x1fff_ffff;

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum BodyState {
    AwaitingLabel,
    ParsingPhis,
    ParsingIns,
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum RetCls {
    Void,
    Val(ValCls),
    Sb,
    Ub,
    Sh,
    Uh,
    Typ,
}

impl RetCls {
    fn to_jmp_kind(self) -> JmpKind {
        match self {
            Self::Void => JmpKind::Ret0,
            Self::Val(ValCls::Kw) => JmpKind::Retw,
            Self::Val(ValCls::Kl) => JmpKind::Retl,
            Self::Val(ValCls::Ks) => JmpKind::Rets,
            Self::Val(ValCls::Kd) => JmpKind::Retd,
            Self::Sb => JmpKind::Retsb,
            Self::Ub => JmpKind::Retub,
            Self::Sh => JmpKind::Retsh,
            Self::Uh => JmpKind::Retuh,
            Self::Typ => JmpKind::Retc,
        }
    }
}

fn parse_err(src: &str, filename: &str, span: SimpleSpan, kind: ParseErrorKind) -> CompileError {
    CompileError::Parse {
        filename: filename.to_string(),
        line: line_for_offset(src, span.start),
        span: span.start..span.end,
        kind,
    }
}

fn find_typ(
    types: &IndexVec<TypId, Typ>,
    name: &str,
    src: &str,
    filename: &str,
    span: SimpleSpan,
) -> Result<TypId, CompileError> {
    types
        .as_slice()
        .iter()
        .enumerate()
        .rev()
        .find(|(_, ty)| ty.name == name)
        .map(|(idx, _)| TypId::from_index(idx))
        .ok_or_else(|| {
            parse_err(
                src,
                filename,
                span,
                ParseErrorKind::Other(format!("undefined type :{name}")),
            )
        })
}

fn lower_lnk(
    attrs: Vec<Spanned<AstLinkAttr>>,
    default_align: Option<Align>,
    is_fn: bool,
    src: &str,
    filename: &str,
) -> Result<Lnk, CompileError> {
    let mut lnk = attrs
        .into_iter()
        .try_fold(Lnk::default(), |mut acc, (attr, span)| {
            match attr {
                AstLinkAttr::Export => acc.export = true,
                AstLinkAttr::Thread => {
                    if is_fn {
                        return Err(parse_err(
                            src,
                            filename,
                            span,
                            ParseErrorKind::Other("only data may have thread linkage".to_string()),
                        ));
                    }
                    acc.thread = true;
                }
                AstLinkAttr::Common => acc.common = true,
                AstLinkAttr::Section { name, flags } => {
                    if acc.sec.is_some() {
                        return Err(parse_err(
                            src,
                            filename,
                            span,
                            ParseErrorKind::Other("only one section allowed".to_string()),
                        ));
                    }
                    acc.sec = Some(name);
                    acc.sec_flags = flags;
                }
            }
            Ok(acc)
        })?;
    lnk.align = default_align;
    Ok(lnk)
}

fn resolve_fields(
    raw: Vec<(AstFieldSpec, Option<i64>, SimpleSpan)>,
    type_name: &str,
    types: &IndexVec<TypId, Typ>,
    src: &str,
    filename: &str,
) -> Result<Vec<(FieldKind, u64)>, CompileError> {
    raw.into_iter()
        .map(|(spec, count_opt, span)| {
            let kind = match spec {
                AstFieldSpec::Byte => FieldKind::Byte,
                AstFieldSpec::Half => FieldKind::Half,
                AstFieldSpec::Word => FieldKind::Word,
                AstFieldSpec::Long => FieldKind::Long,
                AstFieldSpec::Single => FieldKind::Single,
                AstFieldSpec::Double => FieldKind::Double,
                AstFieldSpec::Typ(ref tname) => {
                    FieldKind::Typ(find_typ(types, tname, src, filename, span)?)
                }
            };
            let count = match count_opt {
                None => 1u64,
                Some(n) if n >= 0 => n as u64,
                Some(_) => {
                    return Err(parse_err(
                        src,
                        filename,
                        span,
                        ParseErrorKind::TypeSizeOverflow {
                            type_name: type_name.to_string(),
                        },
                    ));
                }
            };
            Ok((kind, count))
        })
        .collect()
}

fn lower_type(
    def: AstTypeDef,
    types: &IndexVec<TypId, Typ>,
    src: &str,
    filename: &str,
) -> Result<Typ, CompileError> {
    let explicit_align = match def.align {
        None => None,
        Some((n, span)) if n < 0 => {
            return Err(parse_err(
                src,
                filename,
                span,
                ParseErrorKind::InvalidAlignment,
            ));
        }
        Some((n, _)) => Some(Align::from_bytes_flooring(n as u64)),
    };

    let line = line_for_offset(src, def.span.start);
    let span_range = def.span.start..def.span.end;
    match def.body {
        AstTypeBody::Dark(size) => {
            let align = explicit_align.ok_or_else(|| {
                parse_err(
                    src,
                    filename,
                    def.span,
                    ParseErrorKind::Other("dark types need alignment".to_string()),
                )
            })?;
            if size < 0 {
                return Err(parse_err(
                    src,
                    filename,
                    def.span,
                    ParseErrorKind::TypeSizeOverflow {
                        type_name: def.name,
                    },
                ));
            }
            Ok(Typ::dark(def.name, align, size as u64))
        }
        AstTypeBody::Struct(raw_fields) => {
            let arm = resolve_fields(raw_fields, &def.name, types, src, filename)?;
            Typ::compute_layout(
                def.name,
                false,
                explicit_align,
                &[arm],
                types,
                filename,
                line,
                span_range,
            )
        }
        AstTypeBody::Union(raw_arms) => {
            let arms: Vec<Vec<(FieldKind, u64)>> = raw_arms
                .into_iter()
                .map(|raw_arm| resolve_fields(raw_arm, &def.name, types, src, filename))
                .collect::<Result<Vec<_>, _>>()?;
            Typ::compute_layout(
                def.name,
                true,
                explicit_align,
                &arms,
                types,
                filename,
                line,
                span_range,
            )
        }
    }
}

fn lower_data(def: AstDataDef, src: &str, filename: &str) -> Result<DataDef, CompileError> {
    let mut lnk = lower_lnk(def.lnk, Some(Align::ALIGN8), false, src, filename)?;
    if let Some((n, span)) = def.align {
        let align = (n > 0)
            .then(|| Align::from_bytes_pow2(n as u64, i8::MAX as u64))
            .flatten()
            .ok_or_else(|| parse_err(src, filename, span, ParseErrorKind::InvalidAlignment))?;
        lnk.align = Some(align);
    }

    let items: Vec<DataItem> = def
        .groups
        .into_iter()
        .flat_map(|(spec, vals)| vals.into_iter().map(move |val| (spec, val)))
        .map(|(spec, (val, span))| match spec {
            AstDataSpec::Zero => match val {
                AstDataVal::Ref(DataRefExpr::Invalid(bad_span)) => Err(parse_err(
                    src,
                    filename,
                    bad_span,
                    ParseErrorKind::InvalidDataOffset,
                )),
                AstDataVal::Ref(DataRefExpr::Int(n)) if n >= 0 => Ok(DataItem::Zero(n as u64)),
                AstDataVal::Ref(DataRefExpr::Int(_)) => Err(parse_err(
                    src,
                    filename,
                    span,
                    ParseErrorKind::Other("negative zero-fill count".to_string()),
                )),
                AstDataVal::Str(_) => Err(parse_err(
                    src,
                    filename,
                    span,
                    ParseErrorKind::UnexpectedToken {
                        expected: "integer zero-fill count".to_string(),
                        found: "string literal".to_string(),
                    },
                )),
                AstDataVal::Ref(_) | AstDataVal::FltS(_) | AstDataVal::FltD(_) => Err(parse_err(
                    src,
                    filename,
                    span,
                    ParseErrorKind::UnexpectedToken {
                        expected: "integer zero-fill count".to_string(),
                        found: "non-integer data item".to_string(),
                    },
                )),
            },
            _ => {
                let width = match spec {
                    AstDataSpec::Byte => DataWidth::Byte,
                    AstDataSpec::Half => DataWidth::Half,
                    AstDataSpec::Word | AstDataSpec::Single => DataWidth::Word,
                    AstDataSpec::Long | AstDataSpec::Double => DataWidth::Long,
                    AstDataSpec::Zero => unreachable!(),
                };
                match val {
                    AstDataVal::Str(s) => {
                        if spec == AstDataSpec::Byte {
                            Ok(DataItem::Str(s))
                        } else {
                            Err(parse_err(
                                src,
                                filename,
                                span,
                                ParseErrorKind::UnexpectedToken {
                                    expected: "numeric or symbol data item".to_string(),
                                    found: "string literal".to_string(),
                                },
                            ))
                        }
                    }
                    AstDataVal::Ref(DataRefExpr::Invalid(bad_span)) => Err(parse_err(
                        src,
                        filename,
                        bad_span,
                        ParseErrorKind::InvalidDataOffset,
                    )),
                    AstDataVal::Ref(DataRefExpr::Int(n)) => Ok(DataItem::Int { width, val: n }),
                    AstDataVal::Ref(DataRefExpr::Sym(name)) => Ok(DataItem::SymRef {
                        width,
                        name,
                        offset: 0,
                    }),
                    AstDataVal::Ref(DataRefExpr::SymOff(name, offset)) => Ok(DataItem::SymRef {
                        width,
                        name,
                        offset,
                    }),
                    AstDataVal::FltS(v) => Ok(DataItem::Int {
                        width,
                        val: i64::from(v.to_bits()),
                    }),
                    AstDataVal::FltD(v) => Ok(DataItem::Int {
                        width,
                        val: v.to_bits() as i64,
                    }),
                }
            }
        })
        .collect::<Result<Vec<_>, _>>()?;

    Ok(DataDef {
        name: def.name,
        lnk,
        items,
    })
}

fn intern_tmp(fn_: &mut Fn, tmp_map: &mut HashMap<String, TmpId>, name: &str) -> TmpId {
    if let Some(&tid) = tmp_map.get(name) {
        return tid;
    }
    let tid = fn_.tmps.push(Tmp::new(name, Cls::Kx));
    tmp_map.insert(name.to_string(), tid);
    tid
}

fn intern_con(fn_: &mut Fn, con_map: &mut HashMap<Con, ConId>, con: Con) -> ConId {
    if let Some(&cid) = con_map.get(&con) {
        return cid;
    }
    let cid = fn_.cons.push(con);
    con_map.insert(con, cid);
    cid
}

fn find_or_create_blk(fn_: &mut Fn, blk_map: &mut HashMap<String, BlkId>, name: &str) -> BlkId {
    if let Some(&bid) = blk_map.get(name) {
        return bid;
    }
    let bid = fn_.blks.push(Blk::new(name));
    blk_map.insert(name.to_string(), bid);
    bid
}

fn lower_ref(
    ast_ref: AstRef,
    fn_: &mut Fn,
    tmp_map: &mut HashMap<String, TmpId>,
    con_map: &mut HashMap<Con, ConId>,
    interner: &mut StringInterner,
) -> Ref {
    match ast_ref {
        AstRef::Tmp(name) => Ref::Tmp(intern_tmp(fn_, tmp_map, &name)),
        AstRef::Int(val) => Ref::Con(intern_con(fn_, con_map, Con::int(val))),
        AstRef::FltS(val) => Ref::Con(intern_con(fn_, con_map, Con::single(val))),
        AstRef::FltD(val) => Ref::Con(intern_con(fn_, con_map, Con::double(val))),
        AstRef::Sym { kind, name } => {
            let id = interner.intern(&name);
            Ref::Con(intern_con(fn_, con_map, Con::addr(Sym { kind, id }, 0)))
        }
    }
}

fn require_val_cls(
    (ty, span): Spanned<AstAbiTy>,
    src: &str,
    filename: &str,
) -> Result<ValCls, CompileError> {
    match ty {
        AstAbiTy::Val(v) => Ok(v),
        AstAbiTy::Sb | AstAbiTy::Ub | AstAbiTy::Sh | AstAbiTy::Uh | AstAbiTy::Typ(_) => {
            Err(parse_err(
                src,
                filename,
                span,
                ParseErrorKind::Other("size class must be w, l, s, or d".to_string()),
            ))
        }
    }
}

fn stmt_desc(stmt: &AstStmt) -> String {
    match stmt {
        AstStmt::Label(n) => format!("'@{n}'"),
        AstStmt::Assign { dst, .. } => format!("'%{dst}'"),
        AstStmt::CallVoid { .. } => "'call'".to_string(),
        AstStmt::Blit(_) => "'blit'".to_string(),
        AstStmt::Dbgloc(_) => "'dbgloc'".to_string(),
        AstStmt::VoidOp { op, .. } => format!("'{}'", op.name()),
        AstStmt::Ret(_) => "'ret'".to_string(),
        AstStmt::Jmp(_) => "'jmp'".to_string(),
        AstStmt::Jnz { .. } => "'jnz'".to_string(),
        AstStmt::Hlt => "'hlt'".to_string(),
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_call_args(
    args: Vec<Spanned<AstCallArg>>,
    types: &IndexVec<TypId, Typ>,
    fn_: &mut Fn,
    tmp_map: &mut HashMap<String, TmpId>,
    con_map: &mut HashMap<Con, ConId>,
    interner: &mut StringInterner,
    src: &str,
    filename: &str,
) -> Result<Vec<Ins>, CompileError> {
    let (_, _, ins) = args.into_iter().try_fold(
        (false, false, Vec::new()),
        |(mut has_env, mut has_vararg, mut out), (arg, span)| {
            match arg {
                AstCallArg::Dots => {
                    if has_vararg {
                        return Err(parse_err(
                            src,
                            filename,
                            span,
                            ParseErrorKind::Other("only one '...' allowed".to_string()),
                        ));
                    }
                    has_vararg = true;
                    out.push(Ins::new(
                        Op::Argv,
                        ValCls::Kw,
                        Ref::None,
                        Ref::None,
                        Ref::None,
                    ));
                }
                AstCallArg::Env((r, _)) => {
                    if has_env {
                        return Err(parse_err(
                            src,
                            filename,
                            span,
                            ParseErrorKind::Other("only one environment allowed".to_string()),
                        ));
                    }
                    has_env = true;
                    let arg_ref = lower_ref(r, fn_, tmp_map, con_map, interner);
                    out.push(Ins::new(
                        Op::Arge,
                        ValCls::Kl,
                        Ref::None,
                        arg_ref,
                        Ref::None,
                    ));
                }
                AstCallArg::Typed(ty, (r, _)) => {
                    let arg_ref = lower_ref(r, fn_, tmp_map, con_map, interner);
                    let ins = match ty {
                        AstAbiTy::Typ(name) => {
                            let tid = find_typ(types, &name, src, filename, span)?;
                            Ins::new(Op::Argc, ValCls::Kl, Ref::None, Ref::Type(tid), arg_ref)
                        }
                        AstAbiTy::Sb => {
                            Ins::new(Op::Argsb, ValCls::Kw, Ref::None, arg_ref, Ref::None)
                        }
                        AstAbiTy::Ub => {
                            Ins::new(Op::Argub, ValCls::Kw, Ref::None, arg_ref, Ref::None)
                        }
                        AstAbiTy::Sh => {
                            Ins::new(Op::Argsh, ValCls::Kw, Ref::None, arg_ref, Ref::None)
                        }
                        AstAbiTy::Uh => {
                            Ins::new(Op::Arguh, ValCls::Kw, Ref::None, arg_ref, Ref::None)
                        }
                        AstAbiTy::Val(cls) => Ins::new(Op::Arg, cls, Ref::None, arg_ref, Ref::None),
                    };
                    out.push(ins);
                }
            }
            Ok((has_env, has_vararg, out))
        },
    )?;
    Ok(ins)
}

fn lower_fn(
    def: AstFnDef,
    types: &IndexVec<TypId, Typ>,
    src: &str,
    filename: &str,
    interner: &mut StringInterner,
) -> Result<(Fn, FnLineMap), CompileError> {
    let lnk = lower_lnk(def.lnk, Some(Align::ALIGN16), true, src, filename)?;
    let mut fn_ = Fn::new(def.name, lnk);
    let mut tmp_map: HashMap<String, TmpId> = HashMap::new();
    let mut blk_map: HashMap<String, BlkId> = HashMap::new();
    // Seed only ConId(1) (`CON_Z`), excluding ConId(0) (`UNDEF`) to match `Fn::new_con`.
    let mut con_map: HashMap<Con, ConId> = HashMap::from([(fn_.cons[ConId(1)], ConId(1))]);

    let ret_cls = match def.ret_ty {
        None => RetCls::Void,
        Some((AstAbiTy::Val(v), _)) => RetCls::Val(v),
        Some((AstAbiTy::Sb, _)) => RetCls::Sb,
        Some((AstAbiTy::Ub, _)) => RetCls::Ub,
        Some((AstAbiTy::Sh, _)) => RetCls::Sh,
        Some((AstAbiTy::Uh, _)) => RetCls::Uh,
        Some((AstAbiTy::Typ(name), span)) => {
            let tid = find_typ(types, &name, src, filename, span)?;
            fn_.retty = Some(tid);
            RetCls::Typ
        }
    };

    let (_, has_vararg, entry_pars) = def.params.into_iter().try_fold(
        (false, false, Vec::new()),
        |(mut has_env, mut has_vararg, mut out), (param, span)| {
            if has_vararg {
                return Err(parse_err(
                    src,
                    filename,
                    span,
                    ParseErrorKind::Other("no parameters allowed after '...'".to_string()),
                ));
            }
            match param {
                AstParam::Dots => {
                    has_vararg = true;
                }
                AstParam::Env(name) => {
                    if has_env {
                        return Err(parse_err(
                            src,
                            filename,
                            span,
                            ParseErrorKind::Other("only one environment allowed".to_string()),
                        ));
                    }
                    has_env = true;
                    let tid = intern_tmp(&mut fn_, &mut tmp_map, &name);
                    out.push((
                        Ins::new(Op::Pare, ValCls::Kl, Ref::Tmp(tid), Ref::None, Ref::None),
                        span.start,
                    ));
                }
                AstParam::Typed(ty, name) => {
                    let dst = Ref::Tmp(intern_tmp(&mut fn_, &mut tmp_map, &name));
                    let ins = match ty {
                        AstAbiTy::Typ(tname) => {
                            let tid = find_typ(types, &tname, src, filename, span)?;
                            Ins::new(Op::Parc, ValCls::Kl, dst, Ref::Type(tid), Ref::None)
                        }
                        AstAbiTy::Sb => Ins::new(Op::Parsb, ValCls::Kw, dst, Ref::None, Ref::None),
                        AstAbiTy::Ub => Ins::new(Op::Parub, ValCls::Kw, dst, Ref::None, Ref::None),
                        AstAbiTy::Sh => Ins::new(Op::Parsh, ValCls::Kw, dst, Ref::None, Ref::None),
                        AstAbiTy::Uh => Ins::new(Op::Paruh, ValCls::Kw, dst, Ref::None, Ref::None),
                        AstAbiTy::Val(cls) => Ins::new(Op::Par, cls, dst, Ref::None, Ref::None),
                    };
                    out.push((ins, span.start));
                }
            }
            Ok((has_env, has_vararg, out))
        },
    )?;
    fn_.vararg = has_vararg;

    // Pre-allocate defined labels in source definition order so `fn_.blks` preserves source layout
    // while duplicate-definition checks still fire at the exact duplicate statement below.
    def.body.iter().for_each(|(stmt, _)| {
        if let AstStmt::Label(name) = stmt {
            let _ = find_or_create_blk(&mut fn_, &mut blk_map, name);
        }
    });

    let mut lines = FnLineMap::new(def.span.start);
    let mut state = BodyState::AwaitingLabel;
    let mut curb: Option<BlkId> = None;
    let mut defined = BitSet::new(fn_.blks.len().max(1));
    let mut pending_pars: Option<Vec<(Ins, usize)>> = Some(entry_pars);

    def.body.into_iter().try_for_each(|(stmt, span)| {
        if state == BodyState::AwaitingLabel && !matches!(stmt, AstStmt::Label(_)) {
            return Err(parse_err(
                src,
                filename,
                span,
                ParseErrorKind::UnexpectedToken {
                    expected: "label or '}'".to_string(),
                    found: stmt_desc(&stmt),
                },
            ));
        }

        match stmt {
            AstStmt::Label(name) => {
                let bid = find_or_create_blk(&mut fn_, &mut blk_map, &name);
                if let Some(prev) = curb
                    && fn_.blks[prev].jmp.kind == JmpKind::None
                {
                    fn_.blks[prev].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
                    fn_.blks[prev].s1 = Some(bid);
                    lines.jmp_offsets.set(prev, Some(span.start));
                }
                if defined.contains(bid.index()) {
                    return Err(parse_err(
                        src,
                        filename,
                        span,
                        ParseErrorKind::DuplicateLabel(name),
                    ));
                }
                defined.set(bid.index());
                lines.blk_offsets.set(bid, Some(span.start));
                curb = Some(bid);
                if let Some(pars) = pending_pars.take() {
                    fn_.start = bid;
                    let ins_offsets = lines.ins_offsets.ensure(bid);
                    pars.into_iter().for_each(|(ins, off)| {
                        fn_.blks[bid].ins.push(ins);
                        ins_offsets.push(off);
                    });
                }
                state = BodyState::ParsingPhis;
                Ok(())
            }
            AstStmt::Assign { dst, ty, rhs } => {
                let bid = curb.expect("AwaitingLabel guard guarantees active block");
                let dst_ref = Ref::Tmp(intern_tmp(&mut fn_, &mut tmp_map, &dst));
                match rhs {
                    AstAssignRhs::Phi(entries) => {
                        let cls = require_val_cls(ty, src, filename)?;
                        if state == BodyState::ParsingIns {
                            return Err(parse_err(
                                src,
                                filename,
                                span,
                                ParseErrorKind::UnexpectedPhi,
                            ));
                        }
                        if bid == fn_.start {
                            return Err(parse_err(
                                src,
                                filename,
                                span,
                                ParseErrorKind::PhiInStartBlock,
                            ));
                        }
                        let args: Vec<(BlkId, Ref)> = entries
                            .into_iter()
                            .map(|((lbl_name, _), (r, _))| {
                                let pred_bid =
                                    find_or_create_blk(&mut fn_, &mut blk_map, &lbl_name);
                                let val_ref =
                                    lower_ref(r, &mut fn_, &mut tmp_map, &mut con_map, interner);
                                (pred_bid, val_ref)
                            })
                            .collect();
                        fn_.blks[bid].phis.push(Phi {
                            to: dst_ref,
                            cls,
                            args,
                        });
                        lines.phi_offsets.ensure(bid).push(span.start);
                        state = BodyState::ParsingPhis;
                        Ok(())
                    }
                    AstAssignRhs::Call { callee, args } => {
                        fn_.leaf = false;
                        let callee_ref =
                            lower_ref(callee.0, &mut fn_, &mut tmp_map, &mut con_map, interner);
                        let arg_ins = lower_call_args(
                            args,
                            types,
                            &mut fn_,
                            &mut tmp_map,
                            &mut con_map,
                            interner,
                            src,
                            filename,
                        )?;
                        let (call_cls, arg1) = match ty {
                            (AstAbiTy::Typ(tname), tspan) => {
                                let tid = find_typ(types, &tname, src, filename, tspan)?;
                                (ValCls::Kl, Ref::Type(tid))
                            }
                            (AstAbiTy::Sb | AstAbiTy::Ub | AstAbiTy::Sh | AstAbiTy::Uh, _) => {
                                (ValCls::Kw, Ref::None)
                            }
                            (AstAbiTy::Val(v), _) => (v, Ref::None),
                        };
                        let ins_offsets = lines.ins_offsets.ensure(bid);
                        arg_ins.into_iter().for_each(|ins| {
                            fn_.blks[bid].ins.push(ins);
                            ins_offsets.push(span.start);
                        });
                        fn_.blks[bid].ins.push(Ins::new(
                            Op::Call,
                            call_cls,
                            dst_ref,
                            callee_ref,
                            arg1,
                        ));
                        ins_offsets.push(span.start);
                        state = BodyState::ParsingIns;
                        Ok(())
                    }
                    AstAssignRhs::Op { op: kw, args } => {
                        let cls = require_val_cls(ty, src, filename)?;
                        let op = match kw {
                            Kw::Loadw => Op::Loadsw,
                            Kw::Loadl | Kw::Loads | Kw::Loadd => Op::Load,
                            Kw::Alloc1 | Kw::Alloc2 => Op::Alloc4,
                            Kw::Op(op) => op,
                            _ => {
                                return Err(parse_err(
                                    src,
                                    filename,
                                    span,
                                    ParseErrorKind::Other("invalid instruction".to_string()),
                                ));
                            }
                        };
                        if args.len() > 2 {
                            return Err(parse_err(
                                src,
                                filename,
                                span,
                                ParseErrorKind::InvalidArity {
                                    op: op.name(),
                                    expected: "0..=2",
                                    found: args.len(),
                                },
                            ));
                        }
                        let mut iter = args.into_iter();
                        let a0 = iter
                            .next()
                            .map(|(r, _)| {
                                lower_ref(r, &mut fn_, &mut tmp_map, &mut con_map, interner)
                            })
                            .unwrap_or(Ref::None);
                        let a1 = iter
                            .next()
                            .map(|(r, _)| {
                                lower_ref(r, &mut fn_, &mut tmp_map, &mut con_map, interner)
                            })
                            .unwrap_or(Ref::None);
                        fn_.blks[bid].ins.push(Ins::new(op, cls, dst_ref, a0, a1));
                        lines.ins_offsets.ensure(bid).push(span.start);
                        state = BodyState::ParsingIns;
                        Ok(())
                    }
                }
            }
            AstStmt::CallVoid { callee, args } => {
                let bid = curb.expect("AwaitingLabel guard guarantees active block");
                fn_.leaf = false;
                let callee_ref =
                    lower_ref(callee.0, &mut fn_, &mut tmp_map, &mut con_map, interner);
                let arg_ins = lower_call_args(
                    args,
                    types,
                    &mut fn_,
                    &mut tmp_map,
                    &mut con_map,
                    interner,
                    src,
                    filename,
                )?;
                let ins_offsets = lines.ins_offsets.ensure(bid);
                arg_ins.into_iter().for_each(|ins| {
                    fn_.blks[bid].ins.push(ins);
                    ins_offsets.push(span.start);
                });
                fn_.blks[bid].ins.push(Ins::new(
                    Op::Call,
                    ValCls::Kw,
                    Ref::None,
                    callee_ref,
                    Ref::None,
                ));
                ins_offsets.push(span.start);
                state = BodyState::ParsingIns;
                Ok(())
            }
            AstStmt::Blit(args) => {
                let bid = curb.expect("AwaitingLabel guard guarantees active block");
                if args.len() != 3 {
                    return Err(parse_err(
                        src,
                        filename,
                        span,
                        ParseErrorKind::InvalidArity {
                            op: "blit",
                            expected: "3",
                            found: args.len(),
                        },
                    ));
                }
                let mut iter = args.into_iter();
                let (r0, _) = iter.next().expect("checked len == 3");
                let (r1, _) = iter.next().expect("checked len == 3");
                let (r2, r2_span) = iter.next().expect("checked len == 3");
                let a0 = lower_ref(r0, &mut fn_, &mut tmp_map, &mut con_map, interner);
                let a1 = lower_ref(r1, &mut fn_, &mut tmp_map, &mut con_map, interner);
                let size = match r2 {
                    AstRef::Int(n) if (0..=MAX_BLIT_SIZE).contains(&n) => n as i32,
                    _ => {
                        return Err(parse_err(
                            src,
                            filename,
                            r2_span,
                            ParseErrorKind::InvalidBlitSize,
                        ));
                    }
                };
                fn_.blks[bid]
                    .ins
                    .push(Ins::new(Op::Blit0, ValCls::Kw, Ref::None, a0, a1));
                fn_.blks[bid].ins.push(Ins::new(
                    Op::Blit1,
                    ValCls::Kw,
                    Ref::None,
                    Ref::Int(size),
                    Ref::None,
                ));
                let ins_offsets = lines.ins_offsets.ensure(bid);
                ins_offsets.push(span.start);
                ins_offsets.push(span.start);
                state = BodyState::ParsingIns;
                Ok(())
            }
            AstStmt::Dbgloc(args) => {
                let bid = curb.expect("AwaitingLabel guard guarantees active block");
                if args.is_empty() || args.len() > 2 {
                    return Err(parse_err(
                        src,
                        filename,
                        span,
                        ParseErrorKind::InvalidArity {
                            op: "dbgloc",
                            expected: "1..=2",
                            found: args.len(),
                        },
                    ));
                }
                let mut iter = args.into_iter();
                let (l_ref, l_span) = iter.next().expect("checked non-empty");
                let line_coord = match l_ref {
                    AstRef::Int(n) if (0..=MAX_DBGLOC_COORD).contains(&n) => n as i32,
                    _ => {
                        return Err(parse_err(
                            src,
                            filename,
                            l_span,
                            ParseErrorKind::InvalidDbgloc,
                        ));
                    }
                };
                let col_coord = match iter.next() {
                    None => 0i32,
                    Some((AstRef::Int(n), _)) if (0..=MAX_DBGLOC_COORD).contains(&n) => n as i32,
                    Some((_, c_span)) => {
                        return Err(parse_err(
                            src,
                            filename,
                            c_span,
                            ParseErrorKind::InvalidDbgloc,
                        ));
                    }
                };
                fn_.blks[bid].ins.push(Ins::new(
                    Op::Dbgloc,
                    ValCls::Kw,
                    Ref::None,
                    Ref::Int(line_coord),
                    Ref::Int(col_coord),
                ));
                lines.ins_offsets.ensure(bid).push(span.start);
                state = BodyState::ParsingIns;
                Ok(())
            }
            AstStmt::VoidOp { op, args } => {
                let bid = curb.expect("AwaitingLabel guard guarantees active block");
                if op == Op::Vastart && !fn_.vararg {
                    return Err(parse_err(
                        src,
                        filename,
                        span,
                        ParseErrorKind::Other(
                            "cannot use vastart in non-variadic function".to_string(),
                        ),
                    ));
                }
                if args.len() > 2 {
                    return Err(parse_err(
                        src,
                        filename,
                        span,
                        ParseErrorKind::InvalidArity {
                            op: op.name(),
                            expected: "0..=2",
                            found: args.len(),
                        },
                    ));
                }
                let mut iter = args.into_iter();
                let a0 = iter
                    .next()
                    .map(|(r, _)| lower_ref(r, &mut fn_, &mut tmp_map, &mut con_map, interner))
                    .unwrap_or(Ref::None);
                let a1 = iter
                    .next()
                    .map(|(r, _)| lower_ref(r, &mut fn_, &mut tmp_map, &mut con_map, interner))
                    .unwrap_or(Ref::None);
                fn_.blks[bid]
                    .ins
                    .push(Ins::new(op, ValCls::Kw, Ref::None, a0, a1));
                lines.ins_offsets.ensure(bid).push(span.start);
                state = BodyState::ParsingIns;
                Ok(())
            }
            AstStmt::Ret(opt_val) => {
                let bid = curb.expect("AwaitingLabel guard guarantees active block");
                let jmp = match opt_val {
                    None => Jmp::new(JmpKind::Ret0, Ref::None),
                    Some((val, _)) => {
                        if ret_cls == RetCls::Void {
                            return Err(parse_err(
                                src,
                                filename,
                                span,
                                ParseErrorKind::ReturnInVoidFunction,
                            ));
                        }
                        let r = lower_ref(val, &mut fn_, &mut tmp_map, &mut con_map, interner);
                        Jmp::new(ret_cls.to_jmp_kind(), r)
                    }
                };
                fn_.blks[bid].jmp = jmp;
                lines.jmp_offsets.set(bid, Some(span.start));
                state = BodyState::AwaitingLabel;
                Ok(())
            }
            AstStmt::Jmp((target_name, target_span)) => {
                let bid = curb.expect("AwaitingLabel guard guarantees active block");
                let s1 = find_or_create_blk(&mut fn_, &mut blk_map, &target_name);
                if s1 == fn_.start {
                    return Err(parse_err(
                        src,
                        filename,
                        target_span,
                        ParseErrorKind::JumpToStartBlock,
                    ));
                }
                fn_.blks[bid].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
                fn_.blks[bid].s1 = Some(s1);
                lines.jmp_offsets.set(bid, Some(span.start));
                state = BodyState::AwaitingLabel;
                Ok(())
            }
            AstStmt::Jnz {
                arg: (arg, _),
                s1: (l1, sp1),
                s2: (l2, sp2),
            } => {
                let bid = curb.expect("AwaitingLabel guard guarantees active block");
                let cond = lower_ref(arg, &mut fn_, &mut tmp_map, &mut con_map, interner);
                let b1 = find_or_create_blk(&mut fn_, &mut blk_map, &l1);
                let b2 = find_or_create_blk(&mut fn_, &mut blk_map, &l2);
                if b1 == fn_.start {
                    return Err(parse_err(
                        src,
                        filename,
                        sp1,
                        ParseErrorKind::JumpToStartBlock,
                    ));
                }
                if b2 == fn_.start {
                    return Err(parse_err(
                        src,
                        filename,
                        sp2,
                        ParseErrorKind::JumpToStartBlock,
                    ));
                }
                fn_.blks[bid].jmp = Jmp::new(JmpKind::Jnz, cond);
                fn_.blks[bid].s1 = Some(b1);
                fn_.blks[bid].s2 = Some(b2);
                lines.jmp_offsets.set(bid, Some(span.start));
                state = BodyState::AwaitingLabel;
                Ok(())
            }
            AstStmt::Hlt => {
                let bid = curb.expect("AwaitingLabel guard guarantees active block");
                fn_.blks[bid].jmp = Jmp::new(JmpKind::Hlt, Ref::None);
                lines.jmp_offsets.set(bid, Some(span.start));
                state = BodyState::AwaitingLabel;
                Ok(())
            }
        }
    })?;

    let last_bid =
        curb.ok_or_else(|| parse_err(src, filename, def.end_span, ParseErrorKind::EmptyFunction))?;
    if fn_.blks[last_bid].jmp.kind == JmpKind::None {
        return Err(parse_err(
            src,
            filename,
            def.end_span,
            ParseErrorKind::MissingJump,
        ));
    }

    Ok((fn_, lines))
}

/// Lowers parsed AST items into a validated, type-checked `Module`.
pub fn lower_module(
    ast: Vec<Spanned<AstTopItem>>,
    src: &str,
    filename: &str,
    interner: &mut StringInterner,
) -> Result<Module, CompileError> {
    let mut types: IndexVec<TypId, Typ> = IndexVec::new();
    let mut items: Vec<ModuleItem> = Vec::with_capacity(ast.len());

    ast.into_iter().try_for_each(|(item, span)| match item {
        AstTopItem::DbgFile(path) => {
            items.push(ModuleItem::DbgFile(path));
            Ok(())
        }
        AstTopItem::Type(ty_def) => {
            let ty = lower_type(ty_def, &types, src, filename)?;
            types.push(ty);
            Ok(())
        }
        AstTopItem::Data(dat_def) => {
            let dat = lower_data(dat_def, src, filename)?;
            items.push(ModuleItem::Data(dat));
            Ok(())
        }
        AstTopItem::Func(fn_def) => {
            let (mut fn_, lines) = lower_fn(fn_def, &types, src, filename, interner)?;
            typecheck_fn(&mut fn_, src, filename, &lines)?;
            items.push(ModuleItem::Func(fn_));
            Ok(())
        }
        AstTopItem::Err(kind) => Err(parse_err(src, filename, span, kind)),
    })?;

    Ok(Module {
        filename: filename.to_string(),
        types,
        items,
    })
}
