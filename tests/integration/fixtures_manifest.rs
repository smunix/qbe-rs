#[path = "common.rs"]
mod common;

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use itertools::Itertools;

const EXPECTED_EXTENSION_FILES: [&str; 11] = [
    "alloc1_alloc2.ssa",
    "common_data.ssa",
    "dbg_file_loc.ssa",
    "extern_thread_order.ssa",
    "large_rle_type.ssa",
    "multifile_a.ssa",
    "multifile_b.ssa",
    "quoted_globals.ssa",
    "rv64_lp64d_d1_8th.ssa",
    "rv64_lp64d_dd_7th8th.ssa",
    "rv64_lp64d_fl_8th.ssa",
];

const EXPECTED_RV64_FL_DRIVER: &str = "\
#include <stdio.h>
typedef struct { float a; long b; } Fl;
extern long q_fl(long, long, long, long, long, long, long, double, double, double, double, double, double, double, Fl);
int main(void) {
\tFl s = { 26.0f, 100L };
\tprintf(\"%ld\\n\", q_fl(1, 2, 3, 4, 5, 6, 7, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, s));
\treturn 0;
}
";

const EXPECTED_RV64_DD_DRIVER: &str = "\
#include <stdio.h>
typedef struct { double a; double b; } Dd;
extern double q_dd(double, double, double, double, double, double, Dd);
int main(void) {
\tDd s = { 12.5, 24.5 };
\tprintf(\"%.1f\\n\", q_dd(1.0, 2.0, 3.0, 4.0, 5.0, 6.0, s));
\treturn 0;
}
";

const EXPECTED_RV64_D1_DRIVER: &str = "\
#include <stdio.h>
typedef struct { double a; } D1;
extern double q_d1(double, double, double, double, double, double, double, D1);
int main(void) {
\tD1 s = { 42.0 };
\tprintf(\"%.1f\\n\", q_d1(8.0, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, s));
\treturn 0;
}
";

const VALID_TARGETS: [&str; 7] = [
    "any",
    "amd64_sysv",
    "amd64_apple",
    "amd64_win",
    "arm64",
    "arm64_apple",
    "rv64",
];

const VALID_PARSE_KINDS: [&str; 19] = [
    "UnterminatedString",
    "InvalidChar",
    "InvalidFloatLiteral",
    "UnknownKeyword",
    "UnexpectedToken",
    "EmptyFunction",
    "MissingJump",
    "PhiInStartBlock",
    "UnexpectedPhi",
    "DuplicateLabel",
    "JumpToStartBlock",
    "TypeSizeOverflow",
    "InvalidAlignment",
    "InvalidBlitSize",
    "InvalidDbgloc",
    "InvalidArity",
    "InvalidDataOffset",
    "ReturnInVoidFunction",
    "Other",
];

#[derive(Debug, Clone, Eq, PartialEq)]
struct ExpectErrorHeader {
    target: String,
    variant: String,
    parse_kind: Option<String>,
}

impl ExpectErrorHeader {
    fn new(target: &str, variant: &str, parse_kind: Option<&str>) -> Self {
        Self {
            target: target.to_string(),
            variant: variant.to_string(),
            parse_kind: parse_kind.map(str::to_string),
        }
    }
}

fn parse_expect_error_header(line: &str) -> Result<ExpectErrorHeader, String> {
    let body = line
        .strip_prefix("# expect-error: ")
        .ok_or_else(|| format!("missing '# expect-error: ' prefix in line: {line:?}"))?;
    let tokens = body.split_whitespace().collect_vec();
    let (target, variant, parse_kind) = match tokens.as_slice() {
        [target, variant] => (*target, *variant, None),
        [target, variant, kind] => (*target, *variant, Some(*kind)),
        _ => {
            return Err(format!(
                "expected 2 or 3 header tokens after '# expect-error: ', got {}: {line:?}",
                tokens.len()
            ));
        }
    };

    if !VALID_TARGETS.contains(&target) {
        return Err(format!("unknown target '{target}' in header: {line:?}"));
    }

    match (variant, parse_kind) {
        ("Parse", Some(kind)) if VALID_PARSE_KINDS.contains(&kind) => {
            Ok(ExpectErrorHeader::new(target, variant, Some(kind)))
        }
        ("Parse", Some(kind)) => Err(format!(
            "unknown ParseErrorKind '{kind}' in header: {line:?}"
        )),
        ("Parse", None) => Err(format!(
            "Parse header must specify a ParseErrorKind: {line:?}"
        )),
        ("Type" | "InvalidInput" | "UnsupportedTargetFeature", None) => {
            Ok(ExpectErrorHeader::new(target, variant, None))
        }
        ("Type" | "InvalidInput" | "UnsupportedTargetFeature", Some(extra)) => Err(format!(
            "unexpected ParseErrorKind '{extra}' for non-Parse variant '{variant}': {line:?}"
        )),
        _ => Err(format!(
            "unknown CompileError variant '{variant}' in header: {line:?}"
        )),
    }
}

fn sorted_dir_filenames(dir: &Path) -> Vec<String> {
    fs::read_dir(dir)
        .unwrap_or_else(|err| panic!("failed to read fixture directory {}: {err}", dir.display()))
        .map(|entry| {
            entry
                .expect("directory entry readable")
                .file_name()
                .into_string()
                .expect("fixture filename is valid UTF-8")
        })
        .sorted()
        .collect_vec()
}

fn il_lines(src: &str) -> Vec<&str> {
    src.lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .collect_vec()
}

#[test]
fn verify_extensions_manifest_and_metadata() {
    let ext_dir = common::workspace_root().join("tests").join("extensions");
    let actual_files = sorted_dir_filenames(&ext_dir);
    let expected_files = EXPECTED_EXTENSION_FILES
        .into_iter()
        .map(str::to_string)
        .collect_vec();
    assert_eq!(actual_files, expected_files);

    let contents: BTreeMap<String, String> = actual_files
        .iter()
        .map(|name| {
            let text = fs::read_to_string(ext_dir.join(name))
                .unwrap_or_else(|err| panic!("failed to read extensions/{name}: {err}"));
            (name.clone(), text)
        })
        .collect();

    let outputs: BTreeMap<&str, String> = contents
        .iter()
        .map(|(name, src)| (name.as_str(), common::extract_section(src, "output")))
        .collect();

    assert_eq!(
        outputs,
        BTreeMap::from([
            ("alloc1_alloc2.ssa", "42\n".to_string()),
            ("common_data.ssa", "0\n".to_string()),
            ("dbg_file_loc.ssa", "42\n".to_string()),
            ("extern_thread_order.ssa", "1 77 99\n".to_string()),
            ("large_rle_type.ssa", "42\n".to_string()),
            ("multifile_a.ssa", "11.5\n".to_string()),
            ("multifile_b.ssa", "12.5\n".to_string()),
            ("quoted_globals.ssa", "123\n".to_string()),
            ("rv64_lp64d_d1_8th.ssa", "50.0\n".to_string()),
            ("rv64_lp64d_dd_7th8th.ssa", "37.0\n".to_string()),
            ("rv64_lp64d_fl_8th.ssa", "126\n".to_string()),
        ])
    );

    let rv64_drivers: BTreeMap<&str, String> = [
        "rv64_lp64d_d1_8th.ssa",
        "rv64_lp64d_dd_7th8th.ssa",
        "rv64_lp64d_fl_8th.ssa",
    ]
    .into_iter()
    .map(|name| {
        let driver = common::extract_section(&contents[name], "driver");
        (name, driver)
    })
    .collect();

    assert_eq!(
        rv64_drivers,
        BTreeMap::from([
            ("rv64_lp64d_d1_8th.ssa", EXPECTED_RV64_D1_DRIVER.to_string()),
            (
                "rv64_lp64d_dd_7th8th.ssa",
                EXPECTED_RV64_DD_DRIVER.to_string()
            ),
            ("rv64_lp64d_fl_8th.ssa", EXPECTED_RV64_FL_DRIVER.to_string()),
        ])
    );

    let driver_has_main: BTreeMap<&str, bool> = contents
        .iter()
        .map(|(name, src)| {
            let driver = common::extract_section(src, "driver");
            let has_main = driver.lines().any(|line| line == "int main(void) {");
            (name.as_str(), has_main)
        })
        .collect();

    assert_eq!(
        driver_has_main,
        EXPECTED_EXTENSION_FILES
            .into_iter()
            .map(|name| (name, true))
            .collect::<BTreeMap<_, _>>()
    );

    let expected_signatures: BTreeMap<&str, Vec<&str>> = BTreeMap::from([
        (
            "alloc1_alloc2.ssa",
            vec!["%p1 =l alloc1 4", "%p2 =l alloc2 8"],
        ),
        (
            "common_data.ssa",
            vec![
                "common data $comm_buf = align 8 { z 16 }",
                "data $empty_dat = {}",
            ],
        ),
        (
            "dbg_file_loc.ssa",
            vec!["dbgfile \"dbg_file_loc.c\"", "dbgloc 10, 4", "dbgloc 11"],
        ),
        (
            "extern_thread_order.ssa",
            vec![
                "%p =l copy extern thread $et_var",
                "%p =l copy thread extern $et_var",
                "%p =l copy extern $ext_var",
            ],
        ),
        (
            "large_rle_type.ssa",
            vec![
                "type :buf = { b 1073741824 }",
                "export function w $read_first_byte(:buf %b) {",
            ],
        ),
        (
            "multifile_a.ssa",
            vec![
                "dbgfile \"multifile_a.c\"",
                "dbgloc 10, 1",
                "%r =d add %x, d_1.5",
            ],
        ),
        (
            "multifile_b.ssa",
            vec![
                "dbgfile \"multifile_b.c\"",
                "dbgloc 20, 1",
                "%r =d add %x, d_2.5",
            ],
        ),
        (
            "quoted_globals.ssa",
            vec![
                "export data $\"raw.sym\" = align 4 { w 123 }",
                "export function w $\"raw.fn\"() {",
            ],
        ),
        (
            "rv64_lp64d_d1_8th.ssa",
            vec![
                "type :d1 = { d }",
                "export function d $q_d1(d %f0, d %f1, d %f2, d %f3, d %f4, d %f5, d %f6, :d1 %s) {",
            ],
        ),
        (
            "rv64_lp64d_dd_7th8th.ssa",
            vec![
                "type :dd = { d, d }",
                "export function d $q_dd(d %f0, d %f1, d %f2, d %f3, d %f4, d %f5, :dd %s) {",
            ],
        ),
        (
            "rv64_lp64d_fl_8th.ssa",
            vec![
                "type :fl = { s, l }",
                "export function l $q_fl(l %g0, l %g1, l %g2, l %g3, l %g4, l %g5, l %g6, d %f0, d %f1, d %f2, d %f3, d %f4, d %f5, d %f6, :fl %s) {",
            ],
        ),
    ]);

    let missing_signatures: BTreeMap<&str, Vec<&str>> = expected_signatures
        .into_iter()
        .map(|(name, required_lines)| {
            let lines = il_lines(&contents[name]);
            let missing = required_lines
                .into_iter()
                .filter(|req| !lines.contains(req))
                .collect_vec();
            (name, missing)
        })
        .filter(|(_, missing)| !missing.is_empty())
        .collect();

    assert_eq!(missing_signatures, BTreeMap::new());
}

#[test]
fn verify_negative_manifest_and_expect_error_headers() {
    let expected_manifest: BTreeMap<String, ExpectErrorHeader> = BTreeMap::from([
        (
            "alloc_too_large.ssa".to_string(),
            ExpectErrorHeader::new("any", "InvalidInput", None),
        ),
        (
            "arm64_ext_thread.ssa".to_string(),
            ExpectErrorHeader::new("arm64", "UnsupportedTargetFeature", None),
        ),
        (
            "common_nonzero.ssa".to_string(),
            ExpectErrorHeader::new("any", "InvalidInput", None),
        ),
        (
            "env_with_varargs.ssa".to_string(),
            ExpectErrorHeader::new("amd64_sysv", "InvalidInput", None),
        ),
        (
            "invalid_blit_size.ssa".to_string(),
            ExpectErrorHeader::new("any", "Parse", Some("InvalidBlitSize")),
        ),
        (
            "invalid_data_offset.ssa".to_string(),
            ExpectErrorHeader::new("any", "Parse", Some("InvalidDataOffset")),
        ),
        (
            "invalid_dbgloc.ssa".to_string(),
            ExpectErrorHeader::new("any", "Parse", Some("InvalidDbgloc")),
        ),
        (
            "missing_jmp.ssa".to_string(),
            ExpectErrorHeader::new("any", "Parse", Some("MissingJump")),
        ),
        (
            "non_byte_string_data.ssa".to_string(),
            ExpectErrorHeader::new("any", "Parse", Some("UnexpectedToken")),
        ),
        (
            "phi_in_start.ssa".to_string(),
            ExpectErrorHeader::new("any", "Parse", Some("PhiInStartBlock")),
        ),
        (
            "phi_missing_pred.ssa".to_string(),
            ExpectErrorHeader::new("any", "Type", None),
        ),
        (
            "ret_in_void.ssa".to_string(),
            ExpectErrorHeader::new("any", "Parse", Some("ReturnInVoidFunction")),
        ),
        (
            "rv64_ext_offset.ssa".to_string(),
            ExpectErrorHeader::new("rv64", "UnsupportedTargetFeature", None),
        ),
        (
            "rv64_ext_thread.ssa".to_string(),
            ExpectErrorHeader::new("rv64", "UnsupportedTargetFeature", None),
        ),
        (
            "ssa_violation.ssa".to_string(),
            ExpectErrorHeader::new("any", "InvalidInput", None),
        ),
        (
            "type_cls_conflict.ssa".to_string(),
            ExpectErrorHeader::new("any", "Type", None),
        ),
        (
            "type_u64_overflow.ssa".to_string(),
            ExpectErrorHeader::new("any", "Parse", Some("TypeSizeOverflow")),
        ),
        (
            "undef_label.ssa".to_string(),
            ExpectErrorHeader::new("any", "Type", None),
        ),
        (
            "unexpected_phi.ssa".to_string(),
            ExpectErrorHeader::new("any", "Parse", Some("UnexpectedPhi")),
        ),
        (
            "unterminated_str.ssa".to_string(),
            ExpectErrorHeader::new("any", "Parse", Some("UnterminatedString")),
        ),
        (
            "win64_extern_addr.ssa".to_string(),
            ExpectErrorHeader::new("amd64_win", "UnsupportedTargetFeature", None),
        ),
        (
            "win64_extern_call.ssa".to_string(),
            ExpectErrorHeader::new("amd64_win", "UnsupportedTargetFeature", None),
        ),
        (
            "win64_thread.ssa".to_string(),
            ExpectErrorHeader::new("amd64_win", "UnsupportedTargetFeature", None),
        ),
    ]);

    let neg_dir = common::workspace_root().join("tests").join("negative");
    let actual_files = sorted_dir_filenames(&neg_dir);
    let expected_files = expected_manifest.keys().cloned().collect_vec();
    assert_eq!(actual_files, expected_files);

    let parsed_entries: BTreeMap<String, (ExpectErrorHeader, Vec<String>)> = actual_files
        .iter()
        .map(|name| {
            let src = fs::read_to_string(neg_dir.join(name))
                .unwrap_or_else(|err| panic!("failed to read negative/{name}: {err}"));
            let first_line = src
                .lines()
                .next()
                .unwrap_or_else(|| panic!("negative/{name} is empty"));
            let header = parse_expect_error_header(first_line)
                .unwrap_or_else(|err| panic!("negative/{name}: {err}"));
            let body = il_lines(&src).into_iter().map(str::to_string).collect_vec();
            (name.clone(), (header, body))
        })
        .collect();

    let actual_headers: BTreeMap<String, ExpectErrorHeader> = parsed_entries
        .iter()
        .map(|(name, (header, _))| (name.clone(), header.clone()))
        .collect();
    assert_eq!(actual_headers, expected_manifest);

    let bucket_counts: BTreeMap<&str, usize> = actual_headers
        .values()
        .map(|header| header.variant.as_str())
        .counts()
        .into_iter()
        .collect();
    assert_eq!(
        bucket_counts,
        BTreeMap::from([
            ("InvalidInput", 4),
            ("Parse", 10),
            ("Type", 3),
            ("UnsupportedTargetFeature", 6),
        ])
    );

    let expected_triggers: BTreeMap<&str, &str> = BTreeMap::from([
        ("alloc_too_large.ssa", "%p =l alloc8 17179869184"),
        ("arm64_ext_thread.ssa", "%p =l copy extern thread $et"),
        (
            "common_nonzero.ssa",
            "common data $bad_comm = align 4 { w 42 }",
        ),
        (
            "env_with_varargs.ssa",
            "export function w $f(env %e, w %n, ...) {",
        ),
        ("invalid_blit_size.ssa", "blit %src, %dst, 268435456"),
        ("invalid_data_offset.ssa", "data $bad = { l $a + 4 + 8 }"),
        ("invalid_dbgloc.ssa", "dbgloc 536870912, 0"),
        ("missing_jmp.ssa", "%x =w add 1, 2"),
        ("non_byte_string_data.ssa", "data $bad = { w \"hello\" }"),
        ("phi_in_start.ssa", "%x =w phi @start 1"),
        ("phi_missing_pred.ssa", "%x =w phi @a 1"),
        ("ret_in_void.ssa", "ret 0"),
        ("rv64_ext_offset.ssa", "%p =l add extern $x, 8"),
        ("rv64_ext_thread.ssa", "%p =l copy extern thread $et"),
        ("ssa_violation.ssa", "%y =w add %x, 1"),
        ("type_cls_conflict.ssa", "%x =d copy d_1.0"),
        (
            "type_u64_overflow.ssa",
            "type :huge = { l 9223372036854775807 }",
        ),
        ("undef_label.ssa", "jmp @missing"),
        ("unexpected_phi.ssa", "%x =w phi @a 1, @b 2"),
        ("unterminated_str.ssa", "data $s = { b \"unterminated"),
        ("win64_extern_addr.ssa", "%p =l copy extern $g"),
        ("win64_extern_call.ssa", "%r =w call extern $extfn()"),
        ("win64_thread.ssa", "%p =l copy thread $t"),
    ]);

    let missing_triggers: Vec<(&str, &str)> = expected_triggers
        .into_iter()
        .filter(|(name, trigger)| !parsed_entries[*name].1.iter().any(|line| line == trigger))
        .collect_vec();
    assert_eq!(missing_triggers, Vec::<(&str, &str)>::new());

    let ssa_body = &parsed_entries["ssa_violation.ssa"].1;
    let use_idx = ssa_body.iter().position(|line| line == "%y =w add %x, 1");
    let def_idx = ssa_body.iter().position(|line| line == "%x =w copy 2");
    assert!(
        matches!((use_idx, def_idx), (Some(u), Some(d)) if u < d),
        "ssa_violation.ssa must use %x before defining %x in the same block: {ssa_body:?}"
    );

    assert_eq!(
        parse_expect_error_header("# wrong-prefix: any Type"),
        Err("missing '# expect-error: ' prefix in line: \"# wrong-prefix: any Type\"".to_string())
    );
    assert_eq!(
        parse_expect_error_header("# expect-error: bogus Type"),
        Err("unknown target 'bogus' in header: \"# expect-error: bogus Type\"".to_string())
    );
    assert_eq!(
        parse_expect_error_header("# expect-error: any Parse"),
        Err(
            "Parse header must specify a ParseErrorKind: \"# expect-error: any Parse\"".to_string()
        )
    );
    assert_eq!(
        parse_expect_error_header("# expect-error: any Type MissingJump"),
        Err("unexpected ParseErrorKind 'MissingJump' for non-Parse variant 'Type': \"# expect-error: any Type MissingJump\"".to_string())
    );
}
