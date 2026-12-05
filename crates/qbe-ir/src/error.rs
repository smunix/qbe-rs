//! Structured compiler error taxonomy replacing process-terminating exits.

use std::ops::Range;

/// Structured syntax and semantic parse error reasons.
#[derive(Debug, Clone, Eq, PartialEq, thiserror::Error)]
pub enum ParseErrorKind {
    #[error("unterminated string literal")]
    UnterminatedString,
    #[error("unexpected character '{0}'")]
    InvalidChar(char),
    #[error("invalid floating-point literal '{0}'")]
    InvalidFloatLiteral(String),
    #[error("unknown keyword '{0}'")]
    UnknownKeyword(String),
    #[error("expected {expected}, found {found}")]
    UnexpectedToken { expected: String, found: String },
    #[error("empty function body")]
    EmptyFunction,
    #[error("missing block terminator jump")]
    MissingJump,
    #[error("phi instruction not allowed in start block")]
    PhiInStartBlock,
    #[error("unexpected phi instruction after non-phi instruction")]
    UnexpectedPhi,
    #[error("multiple definitions of block '@{0}'")]
    DuplicateLabel(String),
    #[error("invalid jump to start block")]
    JumpToStartBlock,
    #[error("aggregate type ':{type_name}' size overflows u64")]
    TypeSizeOverflow { type_name: String },
    #[error("invalid alignment")]
    InvalidAlignment,
    #[error("invalid blit size (must be constant in 0..=0x0fff_ffff)")]
    InvalidBlitSize,
    #[error("invalid dbgloc coordinate (must be constant in 0..=0x1fff_ffff)")]
    InvalidDbgloc,
    #[error("invalid operand count for '{op}': expected {expected}, found {found}")]
    InvalidArity {
        op: &'static str,
        expected: &'static str,
        found: usize,
    },
    #[error("invalid data symbol offset expression")]
    InvalidDataOffset,
    #[error("return value not allowed in void function")]
    ReturnInVoidFunction,
    #[error("{0}")]
    Other(String),
}

/// Top-level compiler error returned across all library crates.
#[derive(Debug, thiserror::Error)]
pub enum CompileError {
    #[error("{filename}:{line}: parse error: {kind}")]
    Parse {
        filename: String,
        line: usize,
        span: Range<usize>,
        kind: ParseErrorKind,
    },

    #[error("{filename}:{line}: type error: {message}")]
    Type {
        filename: String,
        line: usize,
        message: String,
    },

    #[error("unsupported feature on target '{target}': {feature}")]
    UnsupportedTargetFeature {
        target: &'static str,
        feature: String,
    },

    #[error("invalid IR input in '{context}': {message}")]
    InvalidInput { context: String, message: String },

    #[error("I/O error: {0}")]
    Io(#[from] std::io::Error),

    #[error("internal compiler error in {pass}: {message}")]
    Internal { pass: &'static str, message: String },
}
