//! Two-stage QBE IL lexer and parser.

pub mod lexer;

pub use lexer::{Kw, Token, lex, line_for_offset, parse_hex_f32, parse_hex_f64};
