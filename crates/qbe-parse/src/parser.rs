//! Stage 2 declarative `chumsky` (`pratt`) parser over `&[(Token, SimpleSpan)]`.

use chumsky::error::{RichPattern, RichReason};
use chumsky::input::{Input, ValueInput};
use chumsky::pratt::{infix, left};
use chumsky::prelude::*;
use chumsky::span::SimpleSpan;
use itertools::Itertools;
use qbe_ir::{CompileError, Op, ParseErrorKind, SymKind, ValCls};

use crate::lexer::{Kw, Token, line_for_offset};

pub type Spanned<T> = (T, SimpleSpan);

/// Symbol-plus-offset expression parsed by `chumsky::pratt` inside `data` definitions.
#[derive(Clone, Eq, PartialEq, Debug)]
pub enum DataRefExpr {
    Sym(String),
    Int(i64),
    SymOff(String, i64),
    Invalid(SimpleSpan),
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub enum AstLinkAttr {
    Export,
    Thread,
    Common,
    Section { name: String, flags: Option<String> },
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub enum AstFieldSpec {
    Byte,
    Half,
    Word,
    Long,
    Single,
    Double,
    Typ(String),
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub enum AstTypeBody {
    Dark(i64),
    Struct(Vec<(AstFieldSpec, Option<i64>, SimpleSpan)>),
    Union(Vec<Vec<(AstFieldSpec, Option<i64>, SimpleSpan)>>),
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub struct AstTypeDef {
    pub name: String,
    pub align: Option<(i64, SimpleSpan)>,
    pub body: AstTypeBody,
    pub span: SimpleSpan,
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum AstDataSpec {
    Byte,
    Half,
    Word,
    Long,
    Single,
    Double,
    Zero,
}

#[derive(Clone, PartialEq, Debug)]
pub enum AstDataVal {
    Ref(DataRefExpr),
    FltS(f32),
    FltD(f64),
    Str(String),
}

#[derive(Clone, PartialEq, Debug)]
pub struct AstDataDef {
    pub name: String,
    pub lnk: Vec<Spanned<AstLinkAttr>>,
    pub align: Option<(i64, SimpleSpan)>,
    pub groups: Vec<(AstDataSpec, Vec<Spanned<AstDataVal>>)>,
    pub span: SimpleSpan,
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub enum AstAbiTy {
    Val(ValCls),
    Sb,
    Ub,
    Sh,
    Uh,
    Typ(String),
}

#[derive(Clone, PartialEq, Debug)]
pub enum AstRef {
    Tmp(String),
    Int(i64),
    FltS(f32),
    FltD(f64),
    Sym { kind: SymKind, name: String },
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub enum AstParam {
    Dots,
    Env(String),
    Typed(AstAbiTy, String),
}

#[derive(Clone, PartialEq, Debug)]
pub enum AstCallArg {
    Dots,
    Env(Spanned<AstRef>),
    Typed(AstAbiTy, Spanned<AstRef>),
}

#[derive(Clone, PartialEq, Debug)]
pub enum AstAssignRhs {
    Call {
        callee: Spanned<AstRef>,
        args: Vec<Spanned<AstCallArg>>,
    },
    Phi(Vec<(Spanned<String>, Spanned<AstRef>)>),
    Op {
        op: Kw,
        args: Vec<Spanned<AstRef>>,
    },
}

#[derive(Clone, PartialEq, Debug)]
pub enum AstStmt {
    Label(String),
    Assign {
        dst: String,
        ty: Spanned<AstAbiTy>,
        rhs: AstAssignRhs,
    },
    CallVoid {
        callee: Spanned<AstRef>,
        args: Vec<Spanned<AstCallArg>>,
    },
    Blit(Vec<Spanned<AstRef>>),
    Dbgloc(Vec<Spanned<AstRef>>),
    VoidOp {
        op: Op,
        args: Vec<Spanned<AstRef>>,
    },
    Ret(Option<Spanned<AstRef>>),
    Jmp(Spanned<String>),
    Jnz {
        arg: Spanned<AstRef>,
        s1: Spanned<String>,
        s2: Spanned<String>,
    },
    Hlt,
}

#[derive(Clone, PartialEq, Debug)]
pub struct AstFnDef {
    pub name: String,
    pub lnk: Vec<Spanned<AstLinkAttr>>,
    pub ret_ty: Option<Spanned<AstAbiTy>>,
    pub params: Vec<Spanned<AstParam>>,
    pub body: Vec<Spanned<AstStmt>>,
    pub span: SimpleSpan,
    pub end_span: SimpleSpan,
}

#[derive(Clone, PartialEq, Debug)]
pub enum AstTopItem {
    DbgFile(String),
    Type(AstTypeDef),
    Data(AstDataDef),
    Func(AstFnDef),
    Err(ParseErrorKind),
}

type ParseExtra<'a> = extra::Err<Rich<'a, Token, SimpleSpan, ParseErrorKind>>;

fn is_assign_op(kw: Kw) -> bool {
    match kw {
        Kw::Op(op) => !op.is_store() && op != Op::Vastart && op != Op::Dbgloc,
        Kw::Loadw | Kw::Loadl | Kw::Loads | Kw::Loadd | Kw::Alloc1 | Kw::Alloc2 => true,
        _ => false,
    }
}

fn token_desc(tok: &Token) -> String {
    match tok {
        Token::Newline => "newline".to_string(),
        Token::Comma => "','".to_string(),
        Token::LParen => "'('".to_string(),
        Token::RParen => "')'".to_string(),
        Token::LBrace => "'{'".to_string(),
        Token::RBrace => "'}'".to_string(),
        Token::Eq => "'='".to_string(),
        Token::Plus => "'+'".to_string(),
        Token::Int(n) => format!("integer '{n}'"),
        Token::FltS(v) => format!("float 's_{v}'"),
        Token::FltD(v) => format!("double 'd_{v}'"),
        Token::Tmp(s) => format!("'%{s}'"),
        Token::Lbl(s) => format!("'@{s}'"),
        Token::Typ(s) => format!("':{s}'"),
        Token::Glo(s) => format!("'${s}'"),
        Token::Str(_) => "string literal".to_string(),
        Token::Kw(kw) => format!("keyword '{kw:?}'"),
    }
}

fn data_ref_parser<'a, I>() -> impl Parser<'a, I, DataRefExpr, ParseExtra<'a>> + Clone
where
    I: ValueInput<'a, Token = Token, Span = SimpleSpan>,
{
    let atom = select! {
        Token::Glo(name) => DataRefExpr::Sym(name),
        Token::Int(n) => DataRefExpr::Int(n),
    };

    // Infix `+` intentionally does not consume newlines; any trailing `+` after `pratt`
    // (such as `$a +\n 4` or `$a + %bad`) is rejected as `InvalidDataOffset`.
    atom.pratt((infix(left(1), just(Token::Plus), |lhs, _, rhs, e| {
        match (lhs, rhs) {
            (DataRefExpr::Sym(name), DataRefExpr::Int(off)) => DataRefExpr::SymOff(name, off),
            _ => DataRefExpr::Invalid(e.span()),
        }
    }),))
        .then(just(Token::Plus).map_with(|_, e| e.span()).or_not())
        .try_map(|(expr, trailing_plus), _| match (expr, trailing_plus) {
            (DataRefExpr::Invalid(bad), _) | (_, Some(bad)) => {
                Err(Rich::custom(bad, ParseErrorKind::InvalidDataOffset))
            }
            (valid, None) => Ok(valid),
        })
}

fn abi_ty_parser<'a, I>() -> impl Parser<'a, I, Spanned<AstAbiTy>, ParseExtra<'a>> + Clone
where
    I: ValueInput<'a, Token = Token, Span = SimpleSpan>,
{
    select! {
        Token::Kw(Kw::W) => AstAbiTy::Val(ValCls::Kw),
        Token::Kw(Kw::L) => AstAbiTy::Val(ValCls::Kl),
        Token::Kw(Kw::S) => AstAbiTy::Val(ValCls::Ks),
        Token::Kw(Kw::D) => AstAbiTy::Val(ValCls::Kd),
        Token::Kw(Kw::Sb) => AstAbiTy::Sb,
        Token::Kw(Kw::Ub) => AstAbiTy::Ub,
        Token::Kw(Kw::Sh) => AstAbiTy::Sh,
        Token::Kw(Kw::Uh) => AstAbiTy::Uh,
        Token::Typ(name) => AstAbiTy::Typ(name),
    }
    .map_with(|ty, e| (ty, e.span()))
}

fn ast_ref_parser<'a, I>() -> impl Parser<'a, I, Spanned<AstRef>, ParseExtra<'a>> + Clone
where
    I: ValueInput<'a, Token = Token, Span = SimpleSpan>,
{
    let sym_mod = select! {
        Token::Kw(Kw::Extern) => (true, false),
        Token::Kw(Kw::Thread) => (false, true),
    };

    let modified_sym = sym_mod
        .repeated()
        .at_least(1)
        .fold((false, false), |(e0, t0), (e1, t1)| (e0 || e1, t0 || t1))
        .then(select! { Token::Glo(name) => name })
        .map(|((is_ext, is_thr), name)| {
            let kind = match (is_ext, is_thr) {
                (false, false) => SymKind::Glo,
                (false, true) => SymKind::Thr,
                (true, false) => SymKind::Ext,
                (true, true) => SymKind::ExtThr,
            };
            AstRef::Sym { kind, name }
        });

    choice((
        select! {
            Token::Tmp(name) => AstRef::Tmp(name),
            Token::Int(n) => AstRef::Int(n),
            Token::FltS(v) => AstRef::FltS(v),
            Token::FltD(v) => AstRef::FltD(v),
            Token::Glo(name) => AstRef::Sym {
                kind: SymKind::Glo,
                name,
            },
        },
        modified_sym,
    ))
    .map_with(|r, e| (r, e.span()))
}

fn skip_nl<'a, I>() -> impl Parser<'a, I, (), ParseExtra<'a>> + Clone
where
    I: ValueInput<'a, Token = Token, Span = SimpleSpan>,
{
    just(Token::Newline).repeated()
}

fn module_parser<'a, I>() -> impl Parser<'a, I, Vec<Spanned<AstTopItem>>, ParseExtra<'a>>
where
    I: ValueInput<'a, Token = Token, Span = SimpleSpan>,
{
    let lbl = select! { Token::Lbl(name) => name }.map_with(|name, e| (name, e.span()));
    let abi_ty = abi_ty_parser();
    let ast_ref = ast_ref_parser();

    let field_spec = select! {
        Token::Kw(Kw::B) => AstFieldSpec::Byte,
        Token::Kw(Kw::H) => AstFieldSpec::Half,
        Token::Kw(Kw::W) => AstFieldSpec::Word,
        Token::Kw(Kw::L) => AstFieldSpec::Long,
        Token::Kw(Kw::S) => AstFieldSpec::Single,
        Token::Kw(Kw::D) => AstFieldSpec::Double,
        Token::Typ(name) => AstFieldSpec::Typ(name),
    };

    let field_entry = field_spec
        .then_ignore(skip_nl())
        .then(
            select! { Token::Int(n) => n }
                .then_ignore(skip_nl())
                .or_not(),
        )
        .map_with(|(spec, count), e| (spec, count, e.span()));

    let struct_fields = field_entry
        .separated_by(just(Token::Comma).then_ignore(skip_nl()))
        .allow_trailing()
        .collect::<Vec<_>>();

    let dark_body = select! { Token::Int(n) => AstTypeBody::Dark(n) }.then_ignore(skip_nl());
    let union_body = struct_fields
        .clone()
        .delimited_by(
            just(Token::LBrace).then_ignore(skip_nl()),
            just(Token::RBrace),
        )
        .then_ignore(skip_nl())
        .repeated()
        .at_least(1)
        .collect::<Vec<_>>()
        .map(AstTypeBody::Union);
    let struct_body = struct_fields.map(AstTypeBody::Struct);

    let align_clause = just(Token::Kw(Kw::Align))
        .ignore_then(skip_nl())
        .ignore_then(select! { Token::Int(n) => n }.map_with(|n, e| (n, e.span())))
        .then_ignore(skip_nl())
        .or_not();

    let type_def = just(Token::Kw(Kw::Type))
        .ignore_then(skip_nl())
        .ignore_then(select! { Token::Typ(name) => name })
        .then_ignore(skip_nl())
        .then_ignore(just(Token::Eq))
        .then_ignore(skip_nl())
        .then(align_clause.clone())
        .then(choice((dark_body, union_body, struct_body)).delimited_by(
            just(Token::LBrace).then_ignore(skip_nl()),
            just(Token::RBrace),
        ))
        .map_with(|((name, align), body), e| AstTypeDef {
            name,
            align,
            body,
            span: e.span(),
        });

    let data_spec = select! {
        Token::Kw(Kw::B) => AstDataSpec::Byte,
        Token::Kw(Kw::H) => AstDataSpec::Half,
        Token::Kw(Kw::W) => AstDataSpec::Word,
        Token::Kw(Kw::L) => AstDataSpec::Long,
        Token::Kw(Kw::S) => AstDataSpec::Single,
        Token::Kw(Kw::D) => AstDataSpec::Double,
        Token::Kw(Kw::Z) => AstDataSpec::Zero,
    };

    let data_val = choice((
        data_ref_parser().map(AstDataVal::Ref),
        select! {
            Token::FltS(v) => AstDataVal::FltS(v),
            Token::FltD(v) => AstDataVal::FltD(v),
            Token::Str(s) => AstDataVal::Str(s),
        },
        just(Token::Plus)
            .try_map(|_, span| Err(Rich::custom(span, ParseErrorKind::InvalidDataOffset))),
    ))
    .map_with(|val, e| (val, e.span()));

    let data_group = data_spec.then_ignore(skip_nl()).then(
        data_val
            .then_ignore(skip_nl())
            .repeated()
            .at_least(1)
            .collect::<Vec<_>>(),
    );

    let data_body = data_group
        .separated_by(just(Token::Comma).then_ignore(skip_nl()))
        .allow_trailing()
        .collect::<Vec<_>>()
        .delimited_by(
            just(Token::LBrace).then_ignore(skip_nl()),
            just(Token::RBrace),
        );

    let data_def = just(Token::Kw(Kw::Data))
        .ignore_then(skip_nl())
        .ignore_then(select! { Token::Glo(name) => name })
        .then_ignore(skip_nl())
        .then_ignore(just(Token::Eq))
        .then_ignore(skip_nl())
        .then(align_clause)
        .then(data_body)
        .map_with(|((name, align), groups), e| (name, align, groups, e.span()));

    let param = choice((
        just(Token::Kw(Kw::Dots)).to(AstParam::Dots),
        just(Token::Kw(Kw::Env))
            .ignore_then(select! { Token::Tmp(name) => name })
            .map(AstParam::Env),
        abi_ty
            .clone()
            .then(select! { Token::Tmp(name) => name })
            .map(|((ty, _), name)| AstParam::Typed(ty, name)),
    ))
    .map_with(|p, e| (p, e.span()));

    let param_list = param
        .separated_by(just(Token::Comma))
        .allow_trailing()
        .collect::<Vec<_>>()
        .delimited_by(just(Token::LParen), just(Token::RParen));

    let call_arg = choice((
        just(Token::Kw(Kw::Dots)).to(AstCallArg::Dots),
        just(Token::Kw(Kw::Env))
            .ignore_then(ast_ref.clone())
            .map(AstCallArg::Env),
        abi_ty
            .clone()
            .then(ast_ref.clone())
            .map(|((ty, _), r)| AstCallArg::Typed(ty, r)),
    ))
    .map_with(|arg, e| (arg, e.span()));

    let call_arg_list = call_arg
        .separated_by(just(Token::Comma))
        .allow_trailing()
        .collect::<Vec<_>>()
        .delimited_by(just(Token::LParen), just(Token::RParen));

    let ref_list = ast_ref
        .clone()
        .separated_by(just(Token::Comma))
        .collect::<Vec<_>>();

    let phi_entry = lbl.then(ast_ref.clone());
    let assign_rhs = choice((
        just(Token::Kw(Kw::Call))
            .ignore_then(ast_ref.clone())
            .then(call_arg_list.clone())
            .map(|(callee, args)| AstAssignRhs::Call { callee, args }),
        just(Token::Kw(Kw::Phi))
            .ignore_then(
                phi_entry
                    .separated_by(just(Token::Comma))
                    .collect::<Vec<_>>(),
            )
            .map(AstAssignRhs::Phi),
        select! { Token::Kw(kw) if is_assign_op(kw) => kw }
            .then(ref_list.clone())
            .map(|(op, args)| AstAssignRhs::Op { op, args }),
    ));

    let assign_stmt = select! { Token::Tmp(dst) => dst }
        .then_ignore(just(Token::Eq))
        .then(abi_ty.clone())
        .then(assign_rhs)
        .then_ignore(just(Token::Newline))
        .map(|((dst, ty), rhs)| AstStmt::Assign { dst, ty, rhs });

    let label_stmt =
        select! { Token::Lbl(name) => AstStmt::Label(name) }.then_ignore(just(Token::Newline));

    let jmp_stmt = just(Token::Kw(Kw::Jmp))
        .ignore_then(lbl)
        .then_ignore(just(Token::Newline))
        .map(AstStmt::Jmp);

    let jnz_stmt = just(Token::Kw(Kw::Jnz))
        .ignore_then(ast_ref.clone())
        .then_ignore(just(Token::Comma))
        .then(lbl)
        .then_ignore(just(Token::Comma))
        .then(lbl)
        .then_ignore(just(Token::Newline))
        .map(|((arg, s1), s2)| AstStmt::Jnz { arg, s1, s2 });

    let ret_stmt = just(Token::Kw(Kw::Ret))
        .ignore_then(ast_ref.clone().or_not())
        .then_ignore(just(Token::Newline))
        .map(AstStmt::Ret);

    let void_op_stmt =
        select! { Token::Kw(Kw::Op(op)) if op.is_store() || op == Op::Vastart => op }
            .then(ref_list.clone())
            .then_ignore(just(Token::Newline))
            .map(|(op, args)| AstStmt::VoidOp { op, args });

    let call_void_stmt = just(Token::Kw(Kw::Call))
        .ignore_then(ast_ref)
        .then(call_arg_list)
        .then_ignore(just(Token::Newline))
        .map(|(callee, args)| AstStmt::CallVoid { callee, args });

    let blit_stmt = just(Token::Kw(Kw::Blit))
        .ignore_then(ref_list.clone())
        .then_ignore(just(Token::Newline))
        .map(AstStmt::Blit);

    let dbgloc_stmt = just(Token::Kw(Kw::Op(Op::Dbgloc)))
        .ignore_then(ref_list)
        .then_ignore(just(Token::Newline))
        .map(AstStmt::Dbgloc);

    let hlt_stmt = just(Token::Kw(Kw::Hlt))
        .ignore_then(just(Token::Newline))
        .to(AstStmt::Hlt);

    // Disjoint 1-token statement heads ordered by corpus frequency.
    let stmt = choice((
        assign_stmt,
        void_op_stmt,
        label_stmt,
        jnz_stmt,
        jmp_stmt,
        ret_stmt,
        call_void_stmt,
        blit_stmt,
        dbgloc_stmt,
        hlt_stmt,
    ))
    .map_with(|s, e| (s, e.span()))
    .then_ignore(skip_nl());

    let fn_def = just(Token::Kw(Kw::Function))
        .ignore_then(abi_ty.or_not())
        .then(select! { Token::Glo(name) => name })
        .then(param_list)
        .then_ignore(skip_nl())
        .then_ignore(just(Token::LBrace))
        .then_ignore(skip_nl())
        .then(stmt.repeated().collect::<Vec<_>>())
        .then(just(Token::RBrace).map_with(|_, e| e.span()))
        .map_with(|((((ret_ty, name), params), body), end_span), e| {
            (name, ret_ty, params, body, e.span(), end_span)
        });

    let dbgfile_def =
        just(Token::Kw(Kw::Dbgfile)).ignore_then(select! { Token::Str(path) => path });

    let lnk_attr = choice((
        just(Token::Kw(Kw::Export)).to(AstLinkAttr::Export),
        just(Token::Kw(Kw::Thread)).to(AstLinkAttr::Thread),
        just(Token::Kw(Kw::Common)).to(AstLinkAttr::Common),
        just(Token::Kw(Kw::Section))
            .ignore_then(select! { Token::Str(name) => name })
            .then(select! { Token::Str(flags) => flags }.or_not())
            .map(|(name, flags)| AstLinkAttr::Section { name, flags }),
    ))
    .map_with(|attr, e| (attr, e.span()))
    .then_ignore(skip_nl());

    let top_item = lnk_attr
        .repeated()
        .collect::<Vec<_>>()
        .then(choice((
            fn_def.map(|(name, ret_ty, params, body, span, end_span)| {
                TopBody::Func(name, ret_ty, params, body, span, end_span)
            }),
            data_def.map(|(name, align, groups, span)| TopBody::Data(name, align, groups, span)),
            type_def.map(TopBody::Type),
            dbgfile_def.map(TopBody::DbgFile),
        )))
        .map_with(|(lnk, body), e| {
            let item = match body {
                TopBody::Func(name, ret_ty, params, body, span, end_span) => {
                    AstTopItem::Func(AstFnDef {
                        name,
                        lnk,
                        ret_ty,
                        params,
                        body,
                        span,
                        end_span,
                    })
                }
                TopBody::Data(name, align, groups, span) => AstTopItem::Data(AstDataDef {
                    name,
                    lnk,
                    align,
                    groups,
                    span,
                }),
                TopBody::Type(ty) => {
                    if lnk.is_empty() {
                        AstTopItem::Type(ty)
                    } else {
                        AstTopItem::Err(ParseErrorKind::Other(
                            "only data and function have linkage".to_string(),
                        ))
                    }
                }
                TopBody::DbgFile(path) => {
                    if lnk.is_empty() {
                        AstTopItem::DbgFile(path)
                    } else {
                        AstTopItem::Err(ParseErrorKind::Other(
                            "only data and function have linkage".to_string(),
                        ))
                    }
                }
            };
            (item, e.span())
        })
        .then_ignore(skip_nl());

    skip_nl()
        .ignore_then(top_item.repeated().collect::<Vec<_>>())
        .then_ignore(end())
}

enum TopBody {
    Func(
        String,
        Option<Spanned<AstAbiTy>>,
        Vec<Spanned<AstParam>>,
        Vec<Spanned<AstStmt>>,
        SimpleSpan,
        SimpleSpan,
    ),
    Data(
        String,
        Option<(i64, SimpleSpan)>,
        Vec<(AstDataSpec, Vec<Spanned<AstDataVal>>)>,
        SimpleSpan,
    ),
    Type(AstTypeDef),
    DbgFile(String),
}

/// Parses a lexed token slice into top-level AST items without target dependencies.
pub fn parse_tokens(
    tokens: &[(Token, SimpleSpan)],
    src: &str,
    filename: &str,
) -> Result<Vec<Spanned<AstTopItem>>, CompileError> {
    let eoi = SimpleSpan::from(src.len()..src.len());
    let input = tokens.map(eoi, |(tok, span)| (tok, span));
    module_parser().parse(input).into_result().map_err(|errs| {
        let first = errs
            .into_iter()
            .next()
            .expect("chumsky failure yields at least one error");
        let span = *first.span();
        let line = line_for_offset(src, span.start);
        let kind = match first.into_reason() {
            RichReason::Custom(kind) => kind,
            RichReason::ExpectedFound { expected, found } => {
                let expected_str = if expected.is_empty() {
                    "valid syntax".to_string()
                } else {
                    expected
                        .into_iter()
                        .map(|pat| match pat {
                            RichPattern::Token(t) => token_desc(&t),
                            RichPattern::Label(l) => l.to_string(),
                            RichPattern::Identifier(s) => s,
                            RichPattern::EndOfInput => "end of input".to_string(),
                            RichPattern::Any => "any token".to_string(),
                            _ => "token".to_string(),
                        })
                        .unique()
                        .join(" or ")
                };
                let found_str = found
                    .map(|tok| token_desc(&tok))
                    .unwrap_or_else(|| "end of input".to_string());
                ParseErrorKind::UnexpectedToken {
                    expected: expected_str,
                    found: found_str,
                }
            }
        };
        CompileError::Parse {
            filename: filename.to_string(),
            line,
            span: span.start..span.end,
            kind,
        }
    })
}
