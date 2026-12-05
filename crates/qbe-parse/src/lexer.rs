//! Stage 1 context-sensitive `chumsky` lexer and single-rounding C99 hex-float parser.

use chumsky::error::RichReason;
use chumsky::prelude::*;
use chumsky::span::SimpleSpan;
use qbe_ir::{CompileError, Op, ParseErrorKind};

/// QBE IL keywords covering all public opcodes, aliases, jumps, linkage, and type specifiers.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub enum Kw {
    Op(Op),
    Loadw,
    Loadl,
    Loads,
    Loadd,
    Alloc1,
    Alloc2,
    Blit,
    Call,
    Env,
    Phi,
    Jmp,
    Jnz,
    Ret,
    Hlt,
    Export,
    Thread,
    Extern,
    Common,
    Function,
    Type,
    Data,
    Section,
    Align,
    Dbgfile,
    Sb,
    Ub,
    Sh,
    Uh,
    B,
    H,
    W,
    L,
    S,
    D,
    Z,
    Dots,
}

impl Kw {
    /// Resolves a bare QBE IL identifier to its exact keyword variant.
    pub fn from_keyword(s: &str) -> Option<Self> {
        match s {
            "add" => Some(Self::Op(Op::Add)),
            "sub" => Some(Self::Op(Op::Sub)),
            "neg" => Some(Self::Op(Op::Neg)),
            "div" => Some(Self::Op(Op::Div)),
            "rem" => Some(Self::Op(Op::Rem)),
            "udiv" => Some(Self::Op(Op::Udiv)),
            "urem" => Some(Self::Op(Op::Urem)),
            "mul" => Some(Self::Op(Op::Mul)),
            "and" => Some(Self::Op(Op::And)),
            "or" => Some(Self::Op(Op::Or)),
            "xor" => Some(Self::Op(Op::Xor)),
            "sar" => Some(Self::Op(Op::Sar)),
            "shr" => Some(Self::Op(Op::Shr)),
            "shl" => Some(Self::Op(Op::Shl)),
            "ceqw" => Some(Self::Op(Op::Ceqw)),
            "cnew" => Some(Self::Op(Op::Cnew)),
            "csgew" => Some(Self::Op(Op::Csgew)),
            "csgtw" => Some(Self::Op(Op::Csgtw)),
            "cslew" => Some(Self::Op(Op::Cslew)),
            "csltw" => Some(Self::Op(Op::Csltw)),
            "cugew" => Some(Self::Op(Op::Cugew)),
            "cugtw" => Some(Self::Op(Op::Cugtw)),
            "culew" => Some(Self::Op(Op::Culew)),
            "cultw" => Some(Self::Op(Op::Cultw)),
            "ceql" => Some(Self::Op(Op::Ceql)),
            "cnel" => Some(Self::Op(Op::Cnel)),
            "csgel" => Some(Self::Op(Op::Csgel)),
            "csgtl" => Some(Self::Op(Op::Csgtl)),
            "cslel" => Some(Self::Op(Op::Cslel)),
            "csltl" => Some(Self::Op(Op::Csltl)),
            "cugel" => Some(Self::Op(Op::Cugel)),
            "cugtl" => Some(Self::Op(Op::Cugtl)),
            "culel" => Some(Self::Op(Op::Culel)),
            "cultl" => Some(Self::Op(Op::Cultl)),
            "ceqs" => Some(Self::Op(Op::Ceqs)),
            "cges" => Some(Self::Op(Op::Cges)),
            "cgts" => Some(Self::Op(Op::Cgts)),
            "cles" => Some(Self::Op(Op::Cles)),
            "clts" => Some(Self::Op(Op::Clts)),
            "cnes" => Some(Self::Op(Op::Cnes)),
            "cos" => Some(Self::Op(Op::Cos)),
            "cuos" => Some(Self::Op(Op::Cuos)),
            "ceqd" => Some(Self::Op(Op::Ceqd)),
            "cged" => Some(Self::Op(Op::Cged)),
            "cgtd" => Some(Self::Op(Op::Cgtd)),
            "cled" => Some(Self::Op(Op::Cled)),
            "cltd" => Some(Self::Op(Op::Cltd)),
            "cned" => Some(Self::Op(Op::Cned)),
            "cod" => Some(Self::Op(Op::Cod)),
            "cuod" => Some(Self::Op(Op::Cuod)),
            "storeb" => Some(Self::Op(Op::Storeb)),
            "storeh" => Some(Self::Op(Op::Storeh)),
            "storew" => Some(Self::Op(Op::Storew)),
            "storel" => Some(Self::Op(Op::Storel)),
            "stores" => Some(Self::Op(Op::Stores)),
            "stored" => Some(Self::Op(Op::Stored)),
            "loadsb" => Some(Self::Op(Op::Loadsb)),
            "loadub" => Some(Self::Op(Op::Loadub)),
            "loadsh" => Some(Self::Op(Op::Loadsh)),
            "loaduh" => Some(Self::Op(Op::Loaduh)),
            "loadsw" => Some(Self::Op(Op::Loadsw)),
            "loaduw" => Some(Self::Op(Op::Loaduw)),
            "load" => Some(Self::Op(Op::Load)),
            "extsb" => Some(Self::Op(Op::Extsb)),
            "extub" => Some(Self::Op(Op::Extub)),
            "extsh" => Some(Self::Op(Op::Extsh)),
            "extuh" => Some(Self::Op(Op::Extuh)),
            "extsw" => Some(Self::Op(Op::Extsw)),
            "extuw" => Some(Self::Op(Op::Extuw)),
            "exts" => Some(Self::Op(Op::Exts)),
            "truncd" => Some(Self::Op(Op::Truncd)),
            "stosi" => Some(Self::Op(Op::Stosi)),
            "stoui" => Some(Self::Op(Op::Stoui)),
            "dtosi" => Some(Self::Op(Op::Dtosi)),
            "dtoui" => Some(Self::Op(Op::Dtoui)),
            "swtof" => Some(Self::Op(Op::Swtof)),
            "uwtof" => Some(Self::Op(Op::Uwtof)),
            "sltof" => Some(Self::Op(Op::Sltof)),
            "ultof" => Some(Self::Op(Op::Ultof)),
            "cast" => Some(Self::Op(Op::Cast)),
            "alloc4" => Some(Self::Op(Op::Alloc4)),
            "alloc8" => Some(Self::Op(Op::Alloc8)),
            "alloc16" => Some(Self::Op(Op::Alloc16)),
            "vaarg" => Some(Self::Op(Op::Vaarg)),
            "vastart" => Some(Self::Op(Op::Vastart)),
            "copy" => Some(Self::Op(Op::Copy)),
            "dbgloc" => Some(Self::Op(Op::Dbgloc)),
            "loadw" => Some(Self::Loadw),
            "loadl" => Some(Self::Loadl),
            "loads" => Some(Self::Loads),
            "loadd" => Some(Self::Loadd),
            "alloc1" => Some(Self::Alloc1),
            "alloc2" => Some(Self::Alloc2),
            "blit" => Some(Self::Blit),
            "call" => Some(Self::Call),
            "env" => Some(Self::Env),
            "phi" => Some(Self::Phi),
            "jmp" => Some(Self::Jmp),
            "jnz" => Some(Self::Jnz),
            "ret" => Some(Self::Ret),
            "hlt" => Some(Self::Hlt),
            "export" => Some(Self::Export),
            "thread" => Some(Self::Thread),
            "extern" => Some(Self::Extern),
            "common" => Some(Self::Common),
            "function" => Some(Self::Function),
            "type" => Some(Self::Type),
            "data" => Some(Self::Data),
            "section" => Some(Self::Section),
            "align" => Some(Self::Align),
            "dbgfile" => Some(Self::Dbgfile),
            "sb" => Some(Self::Sb),
            "ub" => Some(Self::Ub),
            "sh" => Some(Self::Sh),
            "uh" => Some(Self::Uh),
            "b" => Some(Self::B),
            "h" => Some(Self::H),
            "w" => Some(Self::W),
            "l" => Some(Self::L),
            "s" => Some(Self::S),
            "d" => Some(Self::D),
            "z" => Some(Self::Z),
            "..." => Some(Self::Dots),
            _ => None,
        }
    }
}

/// Lexical token emitted by Stage 1 for consumption by the Stage 2 token-slice parser.
#[derive(Clone, PartialEq, Debug)]
pub enum Token {
    Newline,
    Comma,
    LParen,
    RParen,
    LBrace,
    RBrace,
    Eq,
    Plus,
    Int(i64),
    FltS(f32),
    FltD(f64),
    Tmp(String),
    Lbl(String),
    Typ(String),
    Glo(String),
    Str(String),
    Kw(Kw),
}

/// Maps a 0-based byte offset in `src` to a 1-based line number.
pub fn line_for_offset(src: &str, offset: usize) -> usize {
    let clamped = offset.min(src.len());
    1 + src.as_bytes()[..clamped]
        .iter()
        .filter(|&&b| b == b'\n')
        .count()
}

fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

/// Single-rounding IEEE-754 binary hex-float conversion directly into the target precision.
fn parse_hex_ieee<
    const MANT_BITS: u32,
    const EXP_BIAS: i32,
    const MIN_EXP: i32,
    const MAX_EXP: i32,
    const SIGN_SHIFT: u32,
>(
    s: &str,
) -> Result<u64, ParseErrorKind> {
    let err = || ParseErrorKind::InvalidFloatLiteral(s.to_string());

    let (neg, rest) = if let Some(r) = s.strip_prefix('-') {
        (true, r)
    } else if let Some(r) = s.strip_prefix('+') {
        (false, r)
    } else {
        (false, s)
    };

    let after_prefix = rest
        .strip_prefix("0x")
        .or_else(|| rest.strip_prefix("0X"))
        .ok_or_else(err)?;

    let p_idx = after_prefix.find(['p', 'P']).ok_or_else(err)?;
    let (mant_str, exp_with_p) = after_prefix.split_at(p_idx);
    let exp_str = &exp_with_p[1..];

    let (exp_neg, exp_digits) = if let Some(r) = exp_str.strip_prefix('-') {
        (true, r)
    } else if let Some(r) = exp_str.strip_prefix('+') {
        (false, r)
    } else {
        (false, exp_str)
    };

    if exp_digits.is_empty() || !exp_digits.bytes().all(|b| b.is_ascii_digit()) {
        return Err(err());
    }

    // Clamp exponent magnitude well outside IEEE-754 range so arbitrary digit counts never overflow i64.
    const EXP_CLAMP: i64 = 1i64 << 50;
    let exp_mag = exp_digits.bytes().fold(0i64, |acc, b| {
        acc.saturating_mul(10)
            .saturating_add(i64::from(b - b'0'))
            .min(EXP_CLAMP)
    });
    let exp_raw = if exp_neg { -exp_mag } else { exp_mag };

    let (int_part, frac_part) = match mant_str.split_once('.') {
        Some((i, f)) => {
            if f.contains('.') {
                return Err(err());
            }
            (i, f)
        }
        None => (mant_str, ""),
    };

    if int_part.is_empty() && frac_part.is_empty() {
        return Err(err());
    }

    // Accumulate up to 120 leading bits into u128 and collapse all further non-zero nibbles into sticky.
    let (sig, sig_bits, sticky, exp_adjust) = int_part
        .bytes()
        .map(|b| (b, false))
        .chain(frac_part.bytes().map(|b| (b, true)))
        .try_fold(
            (0u128, 0u32, false, 0i64),
            |(sig, sig_bits, sticky, exp_adjust), (b, is_frac)| {
                let nibble = hex_nibble(b).ok_or_else(err)?;
                if sig == 0 {
                    if nibble == 0 {
                        let next_adj = if is_frac {
                            exp_adjust.saturating_sub(4)
                        } else {
                            exp_adjust
                        };
                        Ok((0u128, 0u32, sticky, next_adj))
                    } else {
                        let lz = nibble.leading_zeros() - 4;
                        let nb = 4 - lz;
                        let next_adj = if is_frac {
                            exp_adjust.saturating_sub(i64::from(lz) + 1)
                        } else {
                            i64::from(nb) - 1
                        };
                        Ok((u128::from(nibble), nb, sticky, next_adj))
                    }
                } else {
                    let next_adj = if is_frac {
                        exp_adjust
                    } else {
                        exp_adjust.saturating_add(4)
                    };
                    if sig_bits + 4 <= 120 {
                        Ok((
                            (sig << 4) | u128::from(nibble),
                            sig_bits + 4,
                            sticky,
                            next_adj,
                        ))
                    } else {
                        Ok((sig, sig_bits, sticky || nibble != 0, next_adj))
                    }
                }
            },
        )?;

    let sign_bit = if neg { 1u64 << SIGN_SHIFT } else { 0u64 };
    let frac_bits = MANT_BITS - 1;
    let inf_exp = ((MAX_EXP + EXP_BIAS + 1) as u64) << frac_bits;

    if sig == 0 {
        return Ok(sign_bit);
    }

    let exp = exp_raw.saturating_add(exp_adjust);
    if exp > i64::from(MAX_EXP) {
        return Ok(sign_bit | inf_exp);
    }
    if exp < i64::from(MIN_EXP) - i64::from(MANT_BITS) {
        return Ok(sign_bit);
    }

    // Align the leading 1-bit to bit 127 without losing any of the <= 120 collected bits.
    let sig_norm = sig << (128 - sig_bits);

    if exp >= i64::from(MIN_EXP) {
        let shift = 128 - MANT_BITS;
        let mant = (sig_norm >> shift) as u64;
        let rem = sig_norm & ((1u128 << shift) - 1);
        let half = 1u128 << (shift - 1);
        let round_up = rem > half || (rem == half && (sticky || (mant & 1) != 0));

        let (mant_final, exp_final) = if round_up {
            let bumped = mant + 1;
            if bumped == (1u64 << MANT_BITS) {
                (bumped >> 1, exp + 1)
            } else {
                (bumped, exp)
            }
        } else {
            (mant, exp)
        };

        if exp_final > i64::from(MAX_EXP) {
            return Ok(sign_bit | inf_exp);
        }

        let biased_exp = (exp_final + i64::from(EXP_BIAS)) as u64;
        let frac = mant_final & ((1u64 << frac_bits) - 1);
        Ok(sign_bit | (biased_exp << frac_bits) | frac)
    } else {
        let sub_shift = (i64::from(MIN_EXP) - exp) as u32;
        let total_shift = (128 - MANT_BITS) + sub_shift;
        let (mant, rem, half) = if total_shift == 128 {
            (0u64, sig_norm, 1u128 << 127)
        } else {
            (
                (sig_norm >> total_shift) as u64,
                sig_norm & ((1u128 << total_shift) - 1),
                1u128 << (total_shift - 1),
            )
        };
        let round_up = rem > half || (rem == half && (sticky || (mant & 1) != 0));
        // Carrying out of the subnormal fraction naturally sets biased exponent = 1 (min normal).
        let mant_final = if round_up { mant + 1 } else { mant };
        Ok(sign_bit | mant_final)
    }
}

/// Parses a C99 hexadecimal float literal into an IEEE-754 binary32 with exact single rounding.
pub fn parse_hex_f32(s: &str) -> Result<f32, ParseErrorKind> {
    parse_hex_ieee::<24, 127, -126, 127, 31>(s).map(|bits| f32::from_bits(bits as u32))
}

/// Parses a C99 hexadecimal float literal into an IEEE-754 binary64 with exact single rounding.
pub fn parse_hex_f64(s: &str) -> Result<f64, ParseErrorKind> {
    parse_hex_ieee::<53, 1023, -1022, 1023, 63>(s).map(f64::from_bits)
}

#[derive(Copy, Clone)]
enum SpecialFloatKind {
    Inf,
    Nan,
}

fn parse_special_float(s: &str) -> Result<(bool, SpecialFloatKind), ParseErrorKind> {
    let (neg, body) = if let Some(r) = s.strip_prefix('-') {
        (true, r)
    } else if let Some(r) = s.strip_prefix('+') {
        (false, r)
    } else {
        (false, s)
    };
    match body.as_bytes().first().map(u8::to_ascii_lowercase) {
        Some(b'i') => Ok((neg, SpecialFloatKind::Inf)),
        Some(b'n') => Ok((neg, SpecialFloatKind::Nan)),
        _ => Err(ParseErrorKind::InvalidFloatLiteral(s.to_string())),
    }
}

fn parse_special_f32(s: &str) -> Result<f32, ParseErrorKind> {
    parse_special_float(s).map(|(neg, kind)| match (neg, kind) {
        (false, SpecialFloatKind::Inf) => f32::INFINITY,
        (true, SpecialFloatKind::Inf) => f32::NEG_INFINITY,
        (false, SpecialFloatKind::Nan) => f32::NAN,
        (true, SpecialFloatKind::Nan) => -f32::NAN,
    })
}

fn parse_special_f64(s: &str) -> Result<f64, ParseErrorKind> {
    parse_special_float(s).map(|(neg, kind)| match (neg, kind) {
        (false, SpecialFloatKind::Inf) => f64::INFINITY,
        (true, SpecialFloatKind::Inf) => f64::NEG_INFINITY,
        (false, SpecialFloatKind::Nan) => f64::NAN,
        (true, SpecialFloatKind::Nan) => -f64::NAN,
    })
}

#[derive(Copy, Clone)]
enum FloatPrefix {
    Single,
    Double,
}

enum FloatLiteral<'src> {
    Hex(&'src str),
    Dec(&'src str),
    Special(&'src str),
}

fn is_ident_head(c: &char) -> bool {
    c.is_ascii_alphabetic() || *c == '.' || *c == '_'
}

fn is_ident_tail(c: &char) -> bool {
    c.is_ascii_alphanumeric() || *c == '$' || *c == '.' || *c == '_'
}

fn wrap_decimal_u64(digits: &str, neg: bool) -> i64 {
    let raw = digits.bytes().fold(0u64, |acc, b| {
        acc.wrapping_mul(10).wrapping_add(u64::from(b - b'0'))
    });
    let val = if neg { raw.wrapping_neg() } else { raw };
    val as i64
}

type LexExtra<'src> = extra::Err<Rich<'src, char, SimpleSpan, ParseErrorKind>>;

#[derive(Clone)]
enum LexItem {
    Tok(Token),
    Err(ParseErrorKind),
}

fn quoted_body_parser<'src>()
-> impl Parser<'src, &'src str, (bool, &'src str), LexExtra<'src>> + Clone {
    just('"')
        .ignore_then(
            choice((just('\\').then(any()).ignored(), none_of("\"\\").ignored())).repeated(),
        )
        .ignore_then(just('\\').or_not())
        .ignore_then(just('"').or_not())
        .map_with(|closing, e| (closing.is_some(), e.slice()))
}

fn lexer_parser<'src>() -> impl Parser<'src, &'src str, Vec<(LexItem, SimpleSpan)>, LexExtra<'src>>
{
    let hspace = one_of(" \t").repeated();

    let comment = just('#')
        .then(none_of("\n").repeated())
        .then(just('\n').or_not())
        .to(LexItem::Tok(Token::Newline));

    let newline = choice((
        comment,
        just("\r\n").to(LexItem::Tok(Token::Newline)),
        just('\n').to(LexItem::Tok(Token::Newline)),
    ));

    let punct = choice((
        just(',').to(LexItem::Tok(Token::Comma)),
        just('(').to(LexItem::Tok(Token::LParen)),
        just(')').to(LexItem::Tok(Token::RParen)),
        just('{').to(LexItem::Tok(Token::LBrace)),
        just('}').to(LexItem::Tok(Token::RBrace)),
        just('=').to(LexItem::Tok(Token::Eq)),
        just('+').to(LexItem::Tok(Token::Plus)),
    ));

    let ident_slice = any()
        .filter(is_ident_head)
        .then(any().filter(is_ident_tail).repeated())
        .to_slice();

    let sigil_bad_tail = any()
        .map(|c: char| LexItem::Err(ParseErrorKind::InvalidChar(c)))
        .or_not()
        .map(|opt| {
            opt.unwrap_or_else(|| {
                LexItem::Err(ParseErrorKind::UnexpectedToken {
                    expected: "identifier".to_string(),
                    found: "end of input".to_string(),
                })
            })
        });

    let quoted_global = just('$')
        .ignore_then(quoted_body_parser())
        .map(|(closed, slice)| {
            if closed {
                LexItem::Tok(Token::Glo(slice.to_string()))
            } else {
                LexItem::Err(ParseErrorKind::UnterminatedString)
            }
        });

    let sigil = choice((
        just('%').ignore_then(choice((
            ident_slice.map(|s: &str| LexItem::Tok(Token::Tmp(s.to_string()))),
            sigil_bad_tail,
        ))),
        just('@').ignore_then(choice((
            ident_slice.map(|s: &str| LexItem::Tok(Token::Lbl(s.to_string()))),
            sigil_bad_tail,
        ))),
        just(':').ignore_then(choice((
            ident_slice.map(|s: &str| LexItem::Tok(Token::Typ(s.to_string()))),
            sigil_bad_tail,
        ))),
        quoted_global,
        just('$').ignore_then(choice((
            ident_slice.map(|s: &str| LexItem::Tok(Token::Glo(s.to_string()))),
            sigil_bad_tail,
        ))),
    ));

    let string_lit = quoted_body_parser().map(|(closed, slice)| {
        if closed {
            LexItem::Tok(Token::Str(slice.to_string()))
        } else {
            LexItem::Err(ParseErrorKind::UnterminatedString)
        }
    });

    let pos_int = any()
        .filter(char::is_ascii_digit)
        .repeated()
        .at_least(1)
        .to_slice()
        .map(|digits: &str| LexItem::Tok(Token::Int(wrap_decimal_u64(digits, false))));

    let neg_int = just('-')
        .ignore_then(any().filter(char::is_ascii_digit).repeated().to_slice())
        .map(|digits: &str| {
            if digits.is_empty() {
                LexItem::Err(ParseErrorKind::InvalidChar('-'))
            } else {
                LexItem::Tok(Token::Int(wrap_decimal_u64(digits, true)))
            }
        });

    let hex_digits = any().filter(char::is_ascii_hexdigit).repeated();
    let dec_digits = any().filter(char::is_ascii_digit).repeated();

    let hex_mantissa = choice((
        any()
            .filter(char::is_ascii_hexdigit)
            .repeated()
            .at_least(1)
            .then(just('.').then(hex_digits).or_not())
            .ignored(),
        just('.')
            .then(any().filter(char::is_ascii_hexdigit).repeated().at_least(1))
            .ignored(),
    ));
    let hex_exp = one_of("pP")
        .then(one_of("+-").or_not())
        .then(any().filter(char::is_ascii_digit).repeated().at_least(1))
        .ignored();
    let hex_lit = one_of("+-")
        .or_not()
        .then(just('0'))
        .then(one_of("xX"))
        .then(hex_mantissa)
        .then(hex_exp)
        .to_slice()
        .then_ignore(any().filter(is_ident_tail).not())
        .map(FloatLiteral::Hex);

    let dec_mantissa = choice((
        any()
            .filter(char::is_ascii_digit)
            .repeated()
            .at_least(1)
            .then(just('.').then(dec_digits).or_not())
            .ignored(),
        just('.')
            .then(any().filter(char::is_ascii_digit).repeated().at_least(1))
            .ignored(),
    ));
    let dec_exp = one_of("eE")
        .then(one_of("+-").or_not())
        .then(any().filter(char::is_ascii_digit).repeated().at_least(1))
        .ignored();
    let dec_lit = one_of("+-")
        .or_not()
        .then(dec_mantissa)
        .then(dec_exp.or_not())
        .to_slice()
        .then_ignore(any().filter(is_ident_tail).not())
        .map(FloatLiteral::Dec);

    let inf_word = one_of("iI")
        .then(one_of("nN"))
        .then(one_of("fF"))
        .then(
            one_of("iI")
                .then(one_of("nN"))
                .then(one_of("iI"))
                .then(one_of("tT"))
                .then(one_of("yY"))
                .or_not(),
        )
        .ignored();
    let nan_payload = just('(')
        .then(
            any()
                .filter(|c: &char| c.is_ascii_alphanumeric() || *c == '_')
                .repeated(),
        )
        .then(just(')'))
        .ignored();
    let nan_word = one_of("nN")
        .then(one_of("aA"))
        .then(one_of("nN"))
        .then(nan_payload.or_not())
        .ignored();
    let special_lit = one_of("+-")
        .or_not()
        .then(choice((inf_word, nan_word)))
        .to_slice()
        .then_ignore(any().filter(is_ident_tail).not())
        .map(FloatLiteral::Special);

    let float_prefix = choice((
        just("s_").to(FloatPrefix::Single),
        just("d_").to(FloatPrefix::Double),
    ));

    let valid_float = float_prefix
        .then(choice((hex_lit, dec_lit, special_lit)))
        .map(|(pfx, lit)| {
            let res = match (pfx, lit) {
                (FloatPrefix::Single, FloatLiteral::Hex(s)) => parse_hex_f32(s).map(Token::FltS),
                (FloatPrefix::Double, FloatLiteral::Hex(s)) => parse_hex_f64(s).map(Token::FltD),
                (FloatPrefix::Single, FloatLiteral::Dec(s)) => s
                    .parse::<f32>()
                    .map(Token::FltS)
                    .map_err(|_| ParseErrorKind::InvalidFloatLiteral(s.to_string())),
                (FloatPrefix::Double, FloatLiteral::Dec(s)) => s
                    .parse::<f64>()
                    .map(Token::FltD)
                    .map_err(|_| ParseErrorKind::InvalidFloatLiteral(s.to_string())),
                (FloatPrefix::Single, FloatLiteral::Special(s)) => {
                    parse_special_f32(s).map(Token::FltS)
                }
                (FloatPrefix::Double, FloatLiteral::Special(s)) => {
                    parse_special_f64(s).map(Token::FltD)
                }
            };
            match res {
                Ok(tok) => LexItem::Tok(tok),
                Err(kind) => LexItem::Err(kind),
            }
        });

    let bad_float_start = choice((
        one_of("+-").ignored(),
        any().filter(char::is_ascii_digit).ignored(),
        just('.').then(any().filter(char::is_ascii_digit)).ignored(),
    ));
    let bad_float = float_prefix
        .ignore_then(
            bad_float_start
                .then(none_of(" \t\r\n,(){}=#").repeated())
                .to_slice(),
        )
        .map(|raw: &str| LexItem::Err(ParseErrorKind::InvalidFloatLiteral(raw.to_string())));

    let keyword = ident_slice.map(|ident: &str| match Kw::from_keyword(ident) {
        Some(kw) => LexItem::Tok(Token::Kw(kw)),
        None => LexItem::Err(ParseErrorKind::UnknownKeyword(ident.to_string())),
    });

    let bad_char = any().map(|c: char| LexItem::Err(ParseErrorKind::InvalidChar(c)));

    let token = choice((
        newline,
        punct,
        sigil,
        string_lit,
        pos_int,
        neg_int,
        valid_float,
        bad_float,
        keyword,
        bad_char,
    ))
    .map_with(|item, e| (item, e.span()));

    hspace
        .ignore_then(token)
        .repeated()
        .collect::<Vec<_>>()
        .then_ignore(hspace)
        .then_ignore(end())
}

/// Lexes a complete QBE IL translation unit into `(Token, SimpleSpan)` pairs.
pub fn lex(src: &str, filename: &str) -> Result<Vec<(Token, SimpleSpan)>, CompileError> {
    let items = lexer_parser().parse(src).into_result().map_err(|errs| {
        let first = errs
            .into_iter()
            .next()
            .expect("chumsky failure yields at least one error");
        let span = *first.span();
        let line = line_for_offset(src, span.start);
        let kind = match first.into_reason() {
            RichReason::Custom(kind) => kind,
            RichReason::ExpectedFound {
                found: Some(ch), ..
            } => ParseErrorKind::InvalidChar(*ch),
            other => ParseErrorKind::Other(other.to_string()),
        };
        CompileError::Parse {
            filename: filename.to_string(),
            line,
            span: span.start..span.end,
            kind,
        }
    })?;

    items
        .into_iter()
        .map(|(item, span)| match item {
            LexItem::Tok(tok) => Ok((tok, span)),
            LexItem::Err(kind) => Err(CompileError::Parse {
                filename: filename.to_string(),
                line: line_for_offset(src, span.start),
                span: span.start..span.end,
                kind,
            }),
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use itertools::Itertools;
    use qbe_ir::ALL_OPS;
    use std::fs;
    use std::path::{Path, PathBuf};

    fn workspace_root() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .expect("crates/qbe-parse has workspace root ancestor")
            .to_path_buf()
    }

    #[test]
    fn lex_hex_floats_single_rounding() {
        let f32_cases: &[(&str, u32)] = &[
            ("0x0p+0", 0x0000_0000),
            ("-0x0p+0", 0x8000_0000),
            ("0x1p+0", 0x3f80_0000),
            ("0x1p-1", 0x3f00_0000),
            ("0x1p-28", 0x3180_0000),
            ("0x1p-49", 0x2700_0000),
            ("0x1p-100", 0x0d80_0000),
            ("0x1.fffffe091ff3dp+127", 0x7f7f_ffff),
            ("0x1.000001p0", 0x3f80_0000),
            ("0x1.000003p0", 0x3f80_0002),
            ("0x1.00000100000000000001p0", 0x3f80_0001),
            ("0x1.000002ffffffffffffffp0", 0x3f80_0001),
            ("0x1p-149", 0x0000_0001),
            ("0x1p-150", 0x0000_0000),
            ("0x1.0000000000000001p-150", 0x0000_0001),
            ("0x1.0000000000000000000000000000000001p-150", 0x0000_0001),
            ("0x3p-150", 0x0000_0002),
            ("0x1.fffffep-127", 0x0080_0000),
            ("0x1.fffffcp-127", 0x007f_ffff),
            ("0x1.fffffep+127", 0x7f7f_ffff),
            ("0x1.ffffffp+127", 0x7f80_0000),
            ("-0x1.ffffffp+127", 0xff80_0000),
            ("0x1p-1000", 0x0000_0000),
            ("-0x1p-1000", 0x8000_0000),
            ("0x1p+1000", 0x7f80_0000),
            ("-0x1p+1000", 0xff80_0000),
            ("0x0.8p0", 0x3f00_0000),
            ("0x.8p0", 0x3f00_0000),
            ("0x10.p0", 0x4180_0000),
            ("0X1.8P+2", 0x40c0_0000),
        ];

        f32_cases.iter().for_each(|&(lit, expected_bits)| {
            let parsed =
                parse_hex_f32(lit).unwrap_or_else(|e| panic!("parse_hex_f32({lit:?}) failed: {e}"));
            assert_eq!(
                parsed.to_bits(),
                expected_bits,
                "f32 bit mismatch for {lit:?}: got {:#010x}, expected {:#010x}",
                parsed.to_bits(),
                expected_bits
            );
        });

        let f64_cases: &[(&str, u64)] = &[
            ("0x0p+0", 0x0000_0000_0000_0000),
            ("-0x0p+0", 0x8000_0000_0000_0000),
            ("0x1p+0", 0x3ff0_0000_0000_0000),
            ("0x1p-1", 0x3fe0_0000_0000_0000),
            ("0x1p-100", 0x39b0_0000_0000_0000),
            ("0x1p-924", 0x0630_0000_0000_0000),
            ("0x1p-974", 0x0310_0000_0000_0000),
            ("0x1.fffffffffffffp+1023", 0x7fef_ffff_ffff_ffff),
            ("0x1.00000000000008p0", 0x3ff0_0000_0000_0000),
            ("0x1.00000000000018p0", 0x3ff0_0000_0000_0002),
            (
                "0x1.0000000000000800000000000000000001p0",
                0x3ff0_0000_0000_0001,
            ),
            ("0x1p-1074", 0x0000_0000_0000_0001),
            ("0x1p-1075", 0x0000_0000_0000_0000),
            ("0x1.000000000000000001p-1075", 0x0000_0000_0000_0001),
            (
                "0x1.0000000000000000000000000000000001p-1075",
                0x0000_0000_0000_0001,
            ),
            ("0x3p-1075", 0x0000_0000_0000_0002),
            ("0x1.fffffffffffff8p-1023", 0x0010_0000_0000_0000),
            ("0x1.fffffffffffff8p+1023", 0x7ff0_0000_0000_0000),
            ("-0x1.fffffffffffff8p+1023", 0xfff0_0000_0000_0000),
            ("0x1p-2000", 0x0000_0000_0000_0000),
            ("-0x1p-2000", 0x8000_0000_0000_0000),
            ("0x1p+2000", 0x7ff0_0000_0000_0000),
            ("-0x1p+2000", 0xfff0_0000_0000_0000),
            ("0x1p99999999999999999999", 0x7ff0_0000_0000_0000),
            ("0x1p-99999999999999999999", 0x0000_0000_0000_0000),
            ("0x0p99999999999999999999", 0x0000_0000_0000_0000),
            (
                "0x000000000000000000000000000000001.0p0",
                0x3ff0_0000_0000_0000,
            ),
            (
                "0x0.000000000000000000000000000000001p132",
                0x3ff0_0000_0000_0000,
            ),
            (
                "0x100000000000008000000000000000001p-128",
                0x3ff0_0000_0000_0001,
            ),
        ];

        f64_cases.iter().for_each(|&(lit, expected_bits)| {
            let parsed =
                parse_hex_f64(lit).unwrap_or_else(|e| panic!("parse_hex_f64({lit:?}) failed: {e}"));
            assert_eq!(
                parsed.to_bits(),
                expected_bits,
                "f64 bit mismatch for {lit:?}: got {:#018x}, expected {:#018x}",
                parsed.to_bits(),
                expected_bits
            );
        });

        let invalid_hex = [
            "1.0p0",
            "0x1.0",
            "0x.p0",
            "0xp0",
            "0x1p",
            "0x1p+",
            "0x1p0x",
            "0x1p0 ",
            "0x1.2.3p0",
            "0xgp0",
        ];
        invalid_hex.iter().for_each(|&bad| {
            assert_eq!(
                parse_hex_f32(bad),
                Err(ParseErrorKind::InvalidFloatLiteral(bad.to_string()))
            );
            assert_eq!(
                parse_hex_f64(bad),
                Err(ParseErrorKind::InvalidFloatLiteral(bad.to_string()))
            );
        });

        let special_src = "s_nan s_-nan s_NAN(42) d_nan d_-nan d_inf d_-inf d_+infinity s_-INFINITY s_10.10 d_-1 d_0.032 s_1. d_.5 s_1.5e-3 s_-0.0 d_-0.0";
        let toks = lex(special_src, "special.ssa").expect("special floats should lex");
        let kinds: Vec<Token> = toks.into_iter().map(|(t, _)| t).collect();
        assert_eq!(kinds.len(), 17);
        match kinds[0] {
            Token::FltS(v) => assert_eq!(v.to_bits(), f32::NAN.to_bits()),
            ref other => panic!("expected FltS(NAN), got {other:?}"),
        }
        match kinds[1] {
            Token::FltS(v) => assert_eq!(v.to_bits(), (-f32::NAN).to_bits()),
            ref other => panic!("expected FltS(-NAN), got {other:?}"),
        }
        match kinds[2] {
            Token::FltS(v) => assert_eq!(v.to_bits(), f32::NAN.to_bits()),
            ref other => panic!("expected FltS(NAN), got {other:?}"),
        }
        match kinds[3] {
            Token::FltD(v) => assert_eq!(v.to_bits(), f64::NAN.to_bits()),
            ref other => panic!("expected FltD(NAN), got {other:?}"),
        }
        match kinds[4] {
            Token::FltD(v) => assert_eq!(v.to_bits(), (-f64::NAN).to_bits()),
            ref other => panic!("expected FltD(-NAN), got {other:?}"),
        }
        assert_eq!(kinds[5], Token::FltD(f64::INFINITY));
        assert_eq!(kinds[6], Token::FltD(f64::NEG_INFINITY));
        assert_eq!(kinds[7], Token::FltD(f64::INFINITY));
        assert_eq!(kinds[8], Token::FltS(f32::NEG_INFINITY));
        assert_eq!(kinds[9], Token::FltS(10.10_f32));
        assert_eq!(kinds[10], Token::FltD(-1.0_f64));
        assert_eq!(kinds[11], Token::FltD(0.032_f64));
        assert_eq!(kinds[12], Token::FltS(1.0_f32));
        assert_eq!(kinds[13], Token::FltD(0.5_f64));
        assert_eq!(kinds[14], Token::FltS(1.5e-3_f32));
        match kinds[15] {
            Token::FltS(v) => assert_eq!(v.to_bits(), (-0.0_f32).to_bits()),
            ref other => panic!("expected FltS(-0.0), got {other:?}"),
        }
        match kinds[16] {
            Token::FltD(v) => assert_eq!(v.to_bits(), (-0.0_f64).to_bits()),
            ref other => panic!("expected FltD(-0.0), got {other:?}"),
        }
    }

    #[test]
    fn line_for_offset_handles_utf8_and_clamps() {
        assert_eq!(line_for_offset("", 0), 1);
        assert_eq!(line_for_offset("", 10), 1);
        assert_eq!(line_for_offset("é", 0), 1);
        assert_eq!(line_for_offset("é", 1), 1);
        assert_eq!(line_for_offset("é", 2), 1);
        assert_eq!(line_for_offset("é", 99), 1);

        let multi = "é\nβ\nγ";
        assert_eq!(line_for_offset(multi, 0), 1);
        assert_eq!(line_for_offset(multi, 1), 1);
        assert_eq!(line_for_offset(multi, 2), 1);
        assert_eq!(line_for_offset(multi, 3), 2);
        assert_eq!(line_for_offset(multi, 4), 2);
        assert_eq!(line_for_offset(multi, 5), 2);
        assert_eq!(line_for_offset(multi, 6), 3);
        assert_eq!(line_for_offset(multi, 7), 3);
        assert_eq!(line_for_offset(multi, 8), 3);
        assert_eq!(line_for_offset(multi, 100), 3);
    }

    #[test]
    fn lex_wrapping_u64_and_quoted_globals() {
        let src = concat!(
            "18446744073709551615 -9223372036854775808 9223372036854775808 -0 18446744073709551616 -18446744073709551615\n",
            "$\"foo.bar\" \"a\\\"b\\\\c\" \"end\\\\\" # comment\r\n",
            "s sub d div data dbgfile dbgloc ...\n",
            "%a.1 %.6 @_lbl$1 :my.ty $sym$2 , ( ) { } = + # eof comment"
        );
        let tokens = lex(src, "unit.ssa").expect("valid input must lex");
        let only_tokens: Vec<Token> = tokens.iter().map(|(t, _)| t.clone()).collect();
        assert_eq!(
            only_tokens,
            vec![
                Token::Int(-1),
                Token::Int(i64::MIN),
                Token::Int(i64::MIN),
                Token::Int(0),
                Token::Int(0),
                Token::Int(1),
                Token::Newline,
                Token::Glo("\"foo.bar\"".to_string()),
                Token::Str("\"a\\\"b\\\\c\"".to_string()),
                Token::Str("\"end\\\\\"".to_string()),
                Token::Newline,
                Token::Kw(Kw::S),
                Token::Kw(Kw::Op(Op::Sub)),
                Token::Kw(Kw::D),
                Token::Kw(Kw::Op(Op::Div)),
                Token::Kw(Kw::Data),
                Token::Kw(Kw::Dbgfile),
                Token::Kw(Kw::Op(Op::Dbgloc)),
                Token::Kw(Kw::Dots),
                Token::Newline,
                Token::Tmp("a.1".to_string()),
                Token::Tmp(".6".to_string()),
                Token::Lbl("_lbl$1".to_string()),
                Token::Typ("my.ty".to_string()),
                Token::Glo("sym$2".to_string()),
                Token::Comma,
                Token::LParen,
                Token::RParen,
                Token::LBrace,
                Token::RBrace,
                Token::Eq,
                Token::Plus,
                Token::Newline,
            ]
        );

        let span_src = "add %x, 42\n";
        let span_toks = lex(span_src, "span.ssa").expect("span test should lex");
        assert_eq!(
            span_toks,
            vec![
                (Token::Kw(Kw::Op(Op::Add)), SimpleSpan::from(0..3)),
                (Token::Tmp("x".to_string()), SimpleSpan::from(4..6)),
                (Token::Comma, SimpleSpan::from(6..7)),
                (Token::Int(42), SimpleSpan::from(8..10)),
                (Token::Newline, SimpleSpan::from(10..11)),
            ]
        );

        let embedded_nl_src = "\"line1\nline2\" add %x";
        let embedded_toks =
            lex(embedded_nl_src, "embedded_nl.ssa").expect("embedded newline string must lex");
        assert_eq!(
            embedded_toks,
            vec![
                (
                    Token::Str("\"line1\nline2\"".to_string()),
                    SimpleSpan::from(0..13)
                ),
                (Token::Kw(Kw::Op(Op::Add)), SimpleSpan::from(14..17)),
                (Token::Tmp("x".to_string()), SimpleSpan::from(18..20)),
            ]
        );
        assert_eq!(
            line_for_offset(embedded_nl_src, embedded_toks[0].1.start),
            1
        );
        assert_eq!(
            line_for_offset(embedded_nl_src, embedded_toks[1].1.start),
            2
        );
        assert_eq!(
            line_for_offset(embedded_nl_src, embedded_toks[2].1.start),
            2
        );

        let err_after_embedded_nl = lex("\"line1\nline2\" ~", "embedded_nl_err.ssa")
            .expect_err("bad char after embedded newline string must fail");
        match err_after_embedded_nl {
            CompileError::Parse {
                filename,
                line,
                span,
                kind,
            } => {
                assert_eq!(filename, "embedded_nl_err.ssa");
                assert_eq!(line, 2);
                assert_eq!(span, 14..15);
                assert_eq!(kind, ParseErrorKind::InvalidChar('~'));
            }
            other => panic!("unexpected error variant: {other:?}"),
        }
    }

    #[test]
    fn lex_all_public_opcodes_and_keywords() {
        let public_ops: Vec<Op> = ALL_OPS.into_iter().filter(|op| op.is_public()).collect();
        assert_eq!(public_ops.len(), 87);
        public_ops.iter().for_each(|&op| {
            assert_eq!(Kw::from_keyword(op.name()), Some(Kw::Op(op)));
        });

        ALL_OPS
            .into_iter()
            .filter(|op| !op.is_public())
            .for_each(|op| {
                if op == Op::Call {
                    assert_eq!(Kw::from_keyword(op.name()), Some(Kw::Call));
                } else {
                    assert_eq!(
                        Kw::from_keyword(op.name()),
                        None,
                        "internal op {:?} must not be a public keyword",
                        op
                    );
                }
            });

        let non_op_keywords: &[(&str, Kw)] = &[
            ("loadw", Kw::Loadw),
            ("loadl", Kw::Loadl),
            ("loads", Kw::Loads),
            ("loadd", Kw::Loadd),
            ("alloc1", Kw::Alloc1),
            ("alloc2", Kw::Alloc2),
            ("blit", Kw::Blit),
            ("call", Kw::Call),
            ("env", Kw::Env),
            ("phi", Kw::Phi),
            ("jmp", Kw::Jmp),
            ("jnz", Kw::Jnz),
            ("ret", Kw::Ret),
            ("hlt", Kw::Hlt),
            ("export", Kw::Export),
            ("thread", Kw::Thread),
            ("extern", Kw::Extern),
            ("common", Kw::Common),
            ("function", Kw::Function),
            ("type", Kw::Type),
            ("data", Kw::Data),
            ("section", Kw::Section),
            ("align", Kw::Align),
            ("dbgfile", Kw::Dbgfile),
            ("sb", Kw::Sb),
            ("ub", Kw::Ub),
            ("sh", Kw::Sh),
            ("uh", Kw::Uh),
            ("b", Kw::B),
            ("h", Kw::H),
            ("w", Kw::W),
            ("l", Kw::L),
            ("s", Kw::S),
            ("d", Kw::D),
            ("z", Kw::Z),
            ("...", Kw::Dots),
        ];
        non_op_keywords.iter().for_each(|&(text, expected)| {
            assert_eq!(Kw::from_keyword(text), Some(expected));
        });

        assert_eq!(Kw::from_keyword("sw"), None);
        assert_eq!(Kw::from_keyword("uw"), None);
    }

    #[test]
    fn lex_unterminated_string_and_bad_char() {
        let err_unterm = lex("# line 1\ndata $s = { b \"unterminated", "unterm.ssa")
            .expect_err("unterminated string must fail");
        match err_unterm {
            CompileError::Parse {
                filename,
                line,
                span,
                kind,
            } => {
                assert_eq!(filename, "unterm.ssa");
                assert_eq!(line, 2);
                assert_eq!(span, 23..36);
                assert_eq!(kind, ParseErrorKind::UnterminatedString);
            }
            other => panic!("unexpected error variant: {other:?}"),
        }

        let err_unterm_glo =
            lex("data $\"unclosed", "glo.ssa").expect_err("unterminated quoted global must fail");
        match err_unterm_glo {
            CompileError::Parse {
                filename,
                line,
                span,
                kind,
            } => {
                assert_eq!(filename, "glo.ssa");
                assert_eq!(line, 1);
                assert_eq!(span, 5..15);
                assert_eq!(kind, ParseErrorKind::UnterminatedString);
            }
            other => panic!("unexpected error variant: {other:?}"),
        }

        let err_unterm_esc = lex("\"abc\\", "esc.ssa")
            .expect_err("string ending with trailing backslash at EOF must fail");
        match err_unterm_esc {
            CompileError::Parse {
                filename,
                line,
                span,
                kind,
            } => {
                assert_eq!(filename, "esc.ssa");
                assert_eq!(line, 1);
                assert_eq!(span, 0..5);
                assert_eq!(kind, ParseErrorKind::UnterminatedString);
            }
            other => panic!("unexpected error variant: {other:?}"),
        }

        let err_bad = lex("add ~", "bad.ssa").expect_err("invalid char must fail");
        match err_bad {
            CompileError::Parse {
                filename,
                line,
                span,
                kind,
            } => {
                assert_eq!(filename, "bad.ssa");
                assert_eq!(line, 1);
                assert_eq!(span, 4..5);
                assert_eq!(kind, ParseErrorKind::InvalidChar('~'));
            }
            other => panic!("unexpected error variant: {other:?}"),
        }

        let err_dash = lex("add - %x", "dash.ssa").expect_err("bare minus must fail");
        match err_dash {
            CompileError::Parse {
                filename,
                line,
                span,
                kind,
            } => {
                assert_eq!(filename, "dash.ssa");
                assert_eq!(line, 1);
                assert_eq!(span, 4..5);
                assert_eq!(kind, ParseErrorKind::InvalidChar('-'));
            }
            other => panic!("unexpected error variant: {other:?}"),
        }

        let err_s_foo = lex("s_foo", "sfoo.ssa").expect_err("s_foo must backtrack to unknown kw");
        match err_s_foo {
            CompileError::Parse {
                filename,
                line,
                span,
                kind,
            } => {
                assert_eq!(filename, "sfoo.ssa");
                assert_eq!(line, 1);
                assert_eq!(span, 0..5);
                assert_eq!(kind, ParseErrorKind::UnknownKeyword("s_foo".to_string()));
            }
            other => panic!("unexpected error variant: {other:?}"),
        }

        let err_d_foo = lex("d_foo", "dfoo.ssa").expect_err("d_foo must backtrack to unknown kw");
        match err_d_foo {
            CompileError::Parse {
                filename,
                line,
                span,
                kind,
            } => {
                assert_eq!(filename, "dfoo.ssa");
                assert_eq!(line, 1);
                assert_eq!(span, 0..5);
                assert_eq!(kind, ParseErrorKind::UnknownKeyword("d_foo".to_string()));
            }
            other => panic!("unexpected error variant: {other:?}"),
        }

        let err_s_info =
            lex("s_info", "sinfo.ssa").expect_err("s_info must backtrack to unknown kw");
        match err_s_info {
            CompileError::Parse {
                filename,
                line,
                span,
                kind,
            } => {
                assert_eq!(filename, "sinfo.ssa");
                assert_eq!(line, 1);
                assert_eq!(span, 0..6);
                assert_eq!(kind, ParseErrorKind::UnknownKeyword("s_info".to_string()));
            }
            other => panic!("unexpected error variant: {other:?}"),
        }

        let err_bad_flt = lex("s_0x1.0", "badflt.ssa")
            .expect_err("malformed hex float must return invalid float");
        match err_bad_flt {
            CompileError::Parse {
                filename,
                line,
                span,
                kind,
            } => {
                assert_eq!(filename, "badflt.ssa");
                assert_eq!(line, 1);
                assert_eq!(span, 0..7);
                assert_eq!(
                    kind,
                    ParseErrorKind::InvalidFloatLiteral("0x1.0".to_string())
                );
            }
            other => panic!("unexpected error variant: {other:?}"),
        }

        let err_bad_exp =
            lex("d_1e+", "badexp.ssa").expect_err("truncated decimal exponent must fail");
        match err_bad_exp {
            CompileError::Parse {
                filename,
                line,
                span,
                kind,
            } => {
                assert_eq!(filename, "badexp.ssa");
                assert_eq!(line, 1);
                assert_eq!(span, 0..5);
                assert_eq!(kind, ParseErrorKind::InvalidFloatLiteral("1e+".to_string()));
            }
            other => panic!("unexpected error variant: {other:?}"),
        }

        let err_bad_sigil = lex("%123", "sigil.ssa").expect_err("digit after % must fail");
        match err_bad_sigil {
            CompileError::Parse {
                filename,
                line,
                span,
                kind,
            } => {
                assert_eq!(filename, "sigil.ssa");
                assert_eq!(line, 1);
                assert_eq!(span, 0..2);
                assert_eq!(kind, ParseErrorKind::InvalidChar('1'));
            }
            other => panic!("unexpected error variant: {other:?}"),
        }

        let err_eof_sigil = lex("$", "eofsigil.ssa").expect_err("bare $ at EOF must fail");
        match err_eof_sigil {
            CompileError::Parse {
                filename,
                line,
                span,
                kind,
            } => {
                assert_eq!(filename, "eofsigil.ssa");
                assert_eq!(line, 1);
                assert_eq!(span, 0..1);
                assert_eq!(
                    kind,
                    ParseErrorKind::UnexpectedToken {
                        expected: "identifier".to_string(),
                        found: "end of input".to_string(),
                    }
                );
            }
            other => panic!("unexpected error variant: {other:?}"),
        }

        let neg_fixture =
            fs::read_to_string(workspace_root().join("tests/negative/unterminated_str.ssa"))
                .expect("read unterminated_str.ssa");
        let err_neg =
            lex(&neg_fixture, "unterminated_str.ssa").expect_err("unterminated_str.ssa must fail");
        match err_neg {
            CompileError::Parse {
                filename,
                line,
                span,
                kind,
            } => {
                assert_eq!(filename, "unterminated_str.ssa");
                assert_eq!(line, 2);
                assert_eq!(span, 59..73);
                assert_eq!(kind, ParseErrorKind::UnterminatedString);
            }
            other => panic!("unexpected error variant: {other:?}"),
        }
    }

    #[test]
    fn lex_all_77_vendored_corpus_files() {
        let root = workspace_root();
        let fixture_dir = root.join("tests/fixtures/qbe");
        let fixture_paths: Vec<PathBuf> = fs::read_dir(&fixture_dir)
            .expect("tests/fixtures/qbe must exist")
            .map(|e| e.expect("dir entry").path())
            .filter(|p| {
                matches!(
                    p.extension().and_then(|s| s.to_str()),
                    Some("ssa") | Some("qbe")
                )
            })
            .sorted()
            .collect();
        assert_eq!(fixture_paths.len(), 77);

        fixture_paths.iter().for_each(|path| {
            let src = fs::read_to_string(path).expect("read fixture");
            let name = path
                .file_name()
                .and_then(|n| n.to_str())
                .expect("utf8 filename");
            let tokens = lex(&src, name)
                .unwrap_or_else(|e| panic!("failed to lex vendored fixture {name}: {e}"));
            if name == "_slow.qbe" {
                assert_eq!(src.lines().count(), 35_762);
                let hex_f32_bits: Vec<u32> = tokens
                    .iter()
                    .filter_map(|(t, _)| match t {
                        Token::FltS(v) => Some(v.to_bits()),
                        _ => None,
                    })
                    .collect();
                assert_eq!(
                    hex_f32_bits,
                    vec![
                        0x3f00_0000,
                        0x7f7f_ffff,
                        0x3f00_0000,
                        0x7f7f_ffff,
                        0x3180_0000,
                        0x7f7f_ffff,
                        0x0d80_0000,
                        0x3f80_0000,
                        0x0000_0000,
                        0x2700_0000,
                        0x7f7f_ffff,
                        0x0d80_0000,
                    ]
                );
                let hex_f64_bits: Vec<u64> = tokens
                    .iter()
                    .filter_map(|(t, _)| match t {
                        Token::FltD(v) => Some(v.to_bits()),
                        _ => None,
                    })
                    .collect();
                assert_eq!(
                    hex_f64_bits,
                    vec![
                        0x3fe0_0000_0000_0000,
                        0x7fef_ffff_ffff_ffff,
                        0x3fe0_0000_0000_0000,
                        0x7fef_ffff_ffff_ffff,
                        0x0630_0000_0000_0000,
                        0x7fef_ffff_ffff_ffff,
                        0x39b0_0000_0000_0000,
                        0x3ff0_0000_0000_0000,
                        0x0000_0000_0000_0000,
                        0x0310_0000_0000_0000,
                        0x7fef_ffff_ffff_ffff,
                        0x39b0_0000_0000_0000,
                    ]
                );
            }
        });

        let ext_dir = root.join("tests/extensions");
        let ext_paths: Vec<PathBuf> = fs::read_dir(&ext_dir)
            .expect("tests/extensions must exist")
            .map(|e| e.expect("dir entry").path())
            .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("ssa"))
            .sorted()
            .collect();
        assert_eq!(ext_paths.len(), 11);

        ext_paths.iter().for_each(|path| {
            let src = fs::read_to_string(path).expect("read extension fixture");
            let name = path
                .file_name()
                .and_then(|n| n.to_str())
                .expect("utf8 filename");
            let tokens = lex(&src, name)
                .unwrap_or_else(|e| panic!("failed to lex extension fixture {name}: {e}"));
            if name == "quoted_globals.ssa" {
                let head_tokens: Vec<Token> =
                    tokens.iter().take(26).map(|(t, _)| t.clone()).collect();
                assert_eq!(
                    head_tokens,
                    vec![
                        Token::Kw(Kw::Export),
                        Token::Kw(Kw::Data),
                        Token::Glo("\"raw.sym\"".to_string()),
                        Token::Eq,
                        Token::Kw(Kw::Align),
                        Token::Int(4),
                        Token::LBrace,
                        Token::Kw(Kw::W),
                        Token::Int(123),
                        Token::RBrace,
                        Token::Newline,
                        Token::Newline,
                        Token::Kw(Kw::Export),
                        Token::Kw(Kw::Function),
                        Token::Kw(Kw::W),
                        Token::Glo("\"raw.fn\"".to_string()),
                        Token::LParen,
                        Token::RParen,
                        Token::LBrace,
                        Token::Newline,
                        Token::Lbl("start".to_string()),
                        Token::Newline,
                        Token::Tmp("v".to_string()),
                        Token::Eq,
                        Token::Kw(Kw::W),
                        Token::Kw(Kw::Loadw),
                    ]
                );
            }
        });
    }
}
