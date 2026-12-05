#[path = "common.rs"]
mod common;

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::str::FromStr;

use itertools::Itertools;
use qbe_driver::{CompileError, CompileOptions, ParseErrorKind, TargetKind, compile_source};

#[derive(Debug, Clone, Eq, PartialEq)]
struct ExpectedNegativeSpec {
    target: Option<TargetKind>,
    variant: ExpectedVariant,
}

#[derive(Debug, Clone, Eq, PartialEq)]
enum ExpectedVariant {
    Parse(&'static str),
    Type,
    InvalidInput,
    UnsupportedTargetFeature,
}

fn negative_dir() -> PathBuf {
    common::workspace_root().join("tests").join("negative")
}

fn parse_kind_tag(kind: &ParseErrorKind) -> &'static str {
    match kind {
        ParseErrorKind::UnterminatedString => "UnterminatedString",
        ParseErrorKind::InvalidChar(_) => "InvalidChar",
        ParseErrorKind::InvalidFloatLiteral(_) => "InvalidFloatLiteral",
        ParseErrorKind::UnknownKeyword(_) => "UnknownKeyword",
        ParseErrorKind::UnexpectedToken { .. } => "UnexpectedToken",
        ParseErrorKind::EmptyFunction => "EmptyFunction",
        ParseErrorKind::MissingJump => "MissingJump",
        ParseErrorKind::PhiInStartBlock => "PhiInStartBlock",
        ParseErrorKind::UnexpectedPhi => "UnexpectedPhi",
        ParseErrorKind::DuplicateLabel(_) => "DuplicateLabel",
        ParseErrorKind::JumpToStartBlock => "JumpToStartBlock",
        ParseErrorKind::TypeSizeOverflow { .. } => "TypeSizeOverflow",
        ParseErrorKind::InvalidAlignment => "InvalidAlignment",
        ParseErrorKind::InvalidBlitSize => "InvalidBlitSize",
        ParseErrorKind::InvalidDbgloc => "InvalidDbgloc",
        ParseErrorKind::InvalidArity { .. } => "InvalidArity",
        ParseErrorKind::InvalidDataOffset => "InvalidDataOffset",
        ParseErrorKind::ReturnInVoidFunction => "ReturnInVoidFunction",
        ParseErrorKind::Other(_) => "Other",
    }
}

fn parse_header_spec(line: &str) -> ExpectedNegativeSpec {
    let body = line
        .strip_prefix("# expect-error: ")
        .unwrap_or_else(|| panic!("missing '# expect-error: ' header in {line:?}"));
    let tokens = body.split_whitespace().collect_vec();
    let (target_tok, variant_tok, kind_tok) = match tokens.as_slice() {
        [t, v] => (*t, *v, None),
        [t, v, k] => (*t, *v, Some(*k)),
        _ => panic!("unexpected '# expect-error:' token count in {line:?}"),
    };

    let target = if target_tok == "any" {
        None
    } else {
        Some(
            TargetKind::from_str(target_tok)
                .unwrap_or_else(|_| panic!("unknown target '{target_tok}' in {line:?}")),
        )
    };

    let variant = match (variant_tok, kind_tok) {
        ("Parse", Some("InvalidBlitSize")) => ExpectedVariant::Parse("InvalidBlitSize"),
        ("Parse", Some("InvalidDataOffset")) => ExpectedVariant::Parse("InvalidDataOffset"),
        ("Parse", Some("InvalidDbgloc")) => ExpectedVariant::Parse("InvalidDbgloc"),
        ("Parse", Some("MissingJump")) => ExpectedVariant::Parse("MissingJump"),
        ("Parse", Some("UnexpectedToken")) => ExpectedVariant::Parse("UnexpectedToken"),
        ("Parse", Some("PhiInStartBlock")) => ExpectedVariant::Parse("PhiInStartBlock"),
        ("Parse", Some("ReturnInVoidFunction")) => ExpectedVariant::Parse("ReturnInVoidFunction"),
        ("Parse", Some("TypeSizeOverflow")) => ExpectedVariant::Parse("TypeSizeOverflow"),
        ("Parse", Some("UnexpectedPhi")) => ExpectedVariant::Parse("UnexpectedPhi"),
        ("Parse", Some("UnterminatedString")) => ExpectedVariant::Parse("UnterminatedString"),
        ("Type", None) => ExpectedVariant::Type,
        ("InvalidInput", None) => ExpectedVariant::InvalidInput,
        ("UnsupportedTargetFeature", None) => ExpectedVariant::UnsupportedTargetFeature,
        _ => panic!("unsupported expect-error header: {line:?}"),
    };

    ExpectedNegativeSpec { target, variant }
}

fn classify_compile_error(err: &CompileError) -> ExpectedVariant {
    match err {
        CompileError::Parse { kind, .. } => ExpectedVariant::Parse(parse_kind_tag(kind)),
        CompileError::Type { .. } => ExpectedVariant::Type,
        CompileError::InvalidInput { .. } => ExpectedVariant::InvalidInput,
        CompileError::UnsupportedTargetFeature { .. } => ExpectedVariant::UnsupportedTargetFeature,
        other => panic!("unexpected CompileError variant: {other:?}"),
    }
}

#[test]
fn negative_corpus_library_and_cli_reject_all_fixtures() {
    let dir = negative_dir();
    let files = fs::read_dir(&dir)
        .unwrap_or_else(|err| panic!("failed to read {}: {err}", dir.display()))
        .map(|entry| {
            entry
                .expect("dir entry readable")
                .file_name()
                .into_string()
                .expect("filename utf-8")
        })
        .sorted()
        .collect_vec();

    assert_eq!(files.len(), 23);

    let expected_invalid_input: BTreeMap<&str, (&str, &str)> = BTreeMap::from([
        (
            "alloc_too_large.ssa",
            ("f", "invalid alloc size 17179869184"),
        ),
        (
            "common_nonzero.ssa",
            ("emit_dat", "invalid common data definition 'bad_comm'"),
        ),
        (
            "env_with_varargs.ssa",
            (
                "amd64_sysv",
                "sysv abi does not support variadic env functions",
            ),
        ),
        (
            "ssa_violation.ssa",
            ("f", "ssa temporary %x is used undefined in @start"),
        ),
    ]);

    let expected_unsupported_target: BTreeMap<&str, (&str, &str)> = BTreeMap::from([
        (
            "arm64_ext_thread.ssa",
            ("arm64", "extern thread unavailable on arm64"),
        ),
        (
            "rv64_ext_offset.ssa",
            ("rv64", "extern with offset is not supported"),
        ),
        (
            "rv64_ext_thread.ssa",
            ("rv64", "extern thread unavailable on rv64"),
        ),
        (
            "win64_extern_addr.ssa",
            ("amd64_win", "extern/thread unsupported on amd64_win"),
        ),
        (
            "win64_extern_call.ssa",
            ("amd64_win", "extern/thread unsupported on amd64_win"),
        ),
        (
            "win64_thread.ssa",
            ("amd64_win", "extern/thread unsupported on amd64_win"),
        ),
    ]);

    struct NegativeFixtureResult {
        name: String,
        variant: ExpectedVariant,
        invalid_input: Option<(String, String)>,
        unsupported_target: Option<(String, String)>,
    }

    let host = TargetKind::default_for_host();
    let results: Vec<NegativeFixtureResult> = files
        .iter()
        .map(|name| {
            let path = dir.join(name);
            let path_str = path.to_str().expect("fixture path must be valid UTF-8");
            let src = fs::read_to_string(&path)
                .unwrap_or_else(|err| panic!("failed to read {name}: {err}"));
            let first_line = src
                .lines()
                .next()
                .unwrap_or_else(|| panic!("{name} must not be empty"));
            let spec = parse_header_spec(first_line);
            let targets_to_check: Vec<TargetKind> = match spec.target {
                Some(t) => vec![t],
                None => TargetKind::ALL.to_vec(),
            };

            let errors_by_target: Vec<(TargetKind, CompileError)> = targets_to_check
                .iter()
                .map(|&target| {
                    let mut asm_out = Vec::new();
                    let err = compile_source(
                        &src,
                        path_str,
                        target,
                        CompileOptions::default(),
                        &mut asm_out,
                    )
                    .expect_err(&format!(
                        "{name}: expected compile_source error on {target}, but succeeded"
                    ));
                    let actual_variant = classify_compile_error(&err);
                    assert_eq!(
                        actual_variant, spec.variant,
                        "{name}: CompileError variant mismatch on {target} (error: {err})"
                    );
                    match &err {
                        CompileError::InvalidInput { context, message } => {
                            let expected = expected_invalid_input
                                .get(name.as_str())
                                .unwrap_or_else(|| {
                                    panic!("{name}: missing expected InvalidInput diagnostic entry")
                                });
                            assert_eq!(
                                (context.as_str(), message.as_str()),
                                *expected,
                                "{name}: InvalidInput diagnostic mismatch on {target}"
                            );
                        }
                        CompileError::UnsupportedTargetFeature {
                            target: err_tgt,
                            feature,
                        } => {
                            assert_eq!(*err_tgt, target.name(), "{name}: mismatched target field");
                            let expected = expected_unsupported_target
                                .get(name.as_str())
                                .unwrap_or_else(|| {
                                    panic!(
                                        "{name}: missing expected UnsupportedTargetFeature entry"
                                    )
                                });
                            assert_eq!(
                                (*err_tgt, feature.as_str()),
                                *expected,
                                "{name}: UnsupportedTargetFeature diagnostic mismatch on {target}"
                            );
                        }
                        _ => {}
                    }
                    (target, err)
                })
                .collect_vec();

            let cli_target = spec.target.unwrap_or(host);
            let expected_cli_err = errors_by_target
                .iter()
                .find(|(t, _)| *t == cli_target)
                .map(|(_, err)| err)
                .expect("CLI target must be present in checked targets");

            let cli_out = Command::new(env!("CARGO_BIN_EXE_qbe"))
                .args(["-t", cli_target.name(), path_str])
                .output()
                .unwrap_or_else(|e| panic!("{name}: failed to spawn qbe CLI: {e}"));

            assert_eq!(
                cli_out.status.code(),
                Some(1),
                "{name}: CLI must exit with code 1 on {cli_target}"
            );
            assert_eq!(
                String::from_utf8(cli_out.stderr).expect("CLI stderr must be UTF-8"),
                format!("{expected_cli_err}\n"),
                "{name}: CLI stderr must match library CompileError display verbatim"
            );

            let invalid_input = match expected_cli_err {
                CompileError::InvalidInput { context, message } => {
                    Some((context.clone(), message.clone()))
                }
                _ => None,
            };
            let unsupported_target = match expected_cli_err {
                CompileError::UnsupportedTargetFeature { target, feature } => {
                    Some(((*target).to_string(), feature.clone()))
                }
                _ => None,
            };

            NegativeFixtureResult {
                name: name.clone(),
                variant: classify_compile_error(expected_cli_err),
                invalid_input,
                unsupported_target,
            }
        })
        .collect();

    let observed_variants: BTreeMap<String, ExpectedVariant> = results
        .iter()
        .map(|res| (res.name.clone(), res.variant.clone()))
        .collect();
    let observed_invalid_input: BTreeMap<String, (String, String)> = results
        .iter()
        .filter_map(|res| res.invalid_input.clone().map(|d| (res.name.clone(), d)))
        .collect();
    let observed_unsupported_target: BTreeMap<String, (String, String)> = results
        .iter()
        .filter_map(|res| {
            res.unsupported_target
                .clone()
                .map(|d| (res.name.clone(), d))
        })
        .collect();

    assert_eq!(
        observed_invalid_input,
        expected_invalid_input
            .into_iter()
            .map(|(k, (c, m))| (k.to_string(), (c.to_string(), m.to_string())))
            .collect()
    );
    assert_eq!(
        observed_unsupported_target,
        expected_unsupported_target
            .into_iter()
            .map(|(k, (t, f))| (k.to_string(), (t.to_string(), f.to_string())))
            .collect()
    );

    let expected_variants: BTreeMap<String, ExpectedVariant> = BTreeMap::from([
        (
            "alloc_too_large.ssa".to_string(),
            ExpectedVariant::InvalidInput,
        ),
        (
            "arm64_ext_thread.ssa".to_string(),
            ExpectedVariant::UnsupportedTargetFeature,
        ),
        (
            "common_nonzero.ssa".to_string(),
            ExpectedVariant::InvalidInput,
        ),
        (
            "env_with_varargs.ssa".to_string(),
            ExpectedVariant::InvalidInput,
        ),
        (
            "invalid_blit_size.ssa".to_string(),
            ExpectedVariant::Parse("InvalidBlitSize"),
        ),
        (
            "invalid_data_offset.ssa".to_string(),
            ExpectedVariant::Parse("InvalidDataOffset"),
        ),
        (
            "invalid_dbgloc.ssa".to_string(),
            ExpectedVariant::Parse("InvalidDbgloc"),
        ),
        (
            "missing_jmp.ssa".to_string(),
            ExpectedVariant::Parse("MissingJump"),
        ),
        (
            "non_byte_string_data.ssa".to_string(),
            ExpectedVariant::Parse("UnexpectedToken"),
        ),
        (
            "phi_in_start.ssa".to_string(),
            ExpectedVariant::Parse("PhiInStartBlock"),
        ),
        ("phi_missing_pred.ssa".to_string(), ExpectedVariant::Type),
        (
            "ret_in_void.ssa".to_string(),
            ExpectedVariant::Parse("ReturnInVoidFunction"),
        ),
        (
            "rv64_ext_offset.ssa".to_string(),
            ExpectedVariant::UnsupportedTargetFeature,
        ),
        (
            "rv64_ext_thread.ssa".to_string(),
            ExpectedVariant::UnsupportedTargetFeature,
        ),
        (
            "ssa_violation.ssa".to_string(),
            ExpectedVariant::InvalidInput,
        ),
        ("type_cls_conflict.ssa".to_string(), ExpectedVariant::Type),
        (
            "type_u64_overflow.ssa".to_string(),
            ExpectedVariant::Parse("TypeSizeOverflow"),
        ),
        ("undef_label.ssa".to_string(), ExpectedVariant::Type),
        (
            "unexpected_phi.ssa".to_string(),
            ExpectedVariant::Parse("UnexpectedPhi"),
        ),
        (
            "unterminated_str.ssa".to_string(),
            ExpectedVariant::Parse("UnterminatedString"),
        ),
        (
            "win64_extern_addr.ssa".to_string(),
            ExpectedVariant::UnsupportedTargetFeature,
        ),
        (
            "win64_extern_call.ssa".to_string(),
            ExpectedVariant::UnsupportedTargetFeature,
        ),
        (
            "win64_thread.ssa".to_string(),
            ExpectedVariant::UnsupportedTargetFeature,
        ),
    ]);

    assert_eq!(observed_variants, expected_variants);
}

#[test]
fn negative_explicit_type_errors_and_win64_extern_call() {
    let dir = negative_dir();
    let host = TargetKind::default_for_host();

    let type_cases = [
        "type_cls_conflict.ssa",
        "phi_missing_pred.ssa",
        "undef_label.ssa",
    ];

    let type_results: Vec<(String, usize, String)> = type_cases
        .into_iter()
        .map(|name| {
            let src = fs::read_to_string(dir.join(name))
                .unwrap_or_else(|err| panic!("failed to read {name}: {err}"));
            let mut out = Vec::new();
            let err =
                compile_source(&src, name, host, CompileOptions::default(), &mut out).unwrap_err();
            match err {
                CompileError::Type {
                    filename,
                    line,
                    message,
                } => (filename, line, message),
                other => panic!("{name}: expected CompileError::Type, got {other:?}"),
            }
        })
        .collect_vec();

    assert_eq!(
        type_results,
        vec![
            (
                "type_cls_conflict.ssa".to_string(),
                9,
                "temporary %x is assigned with multiple types".to_string(),
            ),
            (
                "phi_missing_pred.ssa".to_string(),
                10,
                "predecessors not matched in phi %x".to_string(),
            ),
            (
                "undef_label.ssa".to_string(),
                4,
                "block @missing is used undefined".to_string(),
            ),
        ]
    );

    let win64_call_src = fs::read_to_string(dir.join("win64_extern_call.ssa"))
        .expect("win64_extern_call.ssa must exist");
    let mut out = Vec::new();
    let err = compile_source(
        &win64_call_src,
        "win64_extern_call.ssa",
        TargetKind::Amd64Win,
        CompileOptions::default(),
        &mut out,
    )
    .unwrap_err();

    match err {
        CompileError::UnsupportedTargetFeature { target, feature } => {
            assert_eq!(target, "amd64_win");
            assert_eq!(feature, "extern/thread unsupported on amd64_win");
        }
        other => panic!(
            "win64_extern_call.ssa: expected CompileError::UnsupportedTargetFeature, got {other:?}"
        ),
    }
}
