#[path = "common.rs"]
mod common;

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::thread;

use itertools::Itertools;
use qbe_driver::{CompileOptions, TargetKind, compile_source};
use tempfile::tempdir;

struct CrossToolchain {
    cc: String,
    qemu: String,
    cc_extra_args: &'static [&'static str],
}

fn require_env(names: &[&str]) -> String {
    names
        .iter()
        .find_map(|name| std::env::var(name).ok().filter(|val| !val.is_empty()))
        .unwrap_or_else(|| {
            panic!(
                "missing required cross-execution environment variable ({})",
                names.iter().join(" or ")
            )
        })
}

fn extensions_dir() -> PathBuf {
    common::workspace_root().join("tests").join("extensions")
}

fn collect_active_fixtures() -> Vec<(String, String)> {
    let dir = common::fixture_dir();
    fs::read_dir(&dir)
        .unwrap_or_else(|err| panic!("failed to read fixture dir {}: {err}", dir.display()))
        .map(|entry| {
            entry
                .expect("fixture entry readable")
                .file_name()
                .into_string()
                .expect("fixture filename must be valid UTF-8")
        })
        .filter(|name| name.ends_with(".ssa") && !name.starts_with('_'))
        .sorted()
        .map(|name| {
            let src = fs::read_to_string(dir.join(&name))
                .unwrap_or_else(|err| panic!("failed to read {name}: {err}"));
            (name, src)
        })
        .collect_vec()
}

fn collect_rv64_lp64d_extensions() -> Vec<(String, String)> {
    let dir = extensions_dir();
    fs::read_dir(&dir)
        .unwrap_or_else(|err| panic!("failed to read extensions dir {}: {err}", dir.display()))
        .map(|entry| {
            entry
                .expect("extension entry readable")
                .file_name()
                .into_string()
                .expect("extension filename must be valid UTF-8")
        })
        .filter(|name| name.starts_with("rv64_lp64d_") && name.ends_with(".ssa"))
        .sorted()
        .map(|name| {
            let src = fs::read_to_string(dir.join(&name))
                .unwrap_or_else(|err| panic!("failed to read {name}: {err}"));
            (name, src)
        })
        .collect_vec()
}

fn expected_driverless_linux() -> Vec<String> {
    [
        "alias1.ssa",
        "cprime.ssa",
        "dynalloc.ssa",
        "echo.ssa",
        "isel5.ssa",
        "load3.ssa",
        "mandel.ssa",
        "mem2.ssa",
        "mem3.ssa",
        "puts10.ssa",
        "queen.ssa",
        "tls.ssa",
    ]
    .into_iter()
    .map(str::to_string)
    .collect_vec()
}

fn run_fixture_cross(
    name: &str,
    src: &str,
    target: TargetKind,
    toolchain: &CrossToolchain,
) -> Result<String, String> {
    let mut asm_bytes = Vec::new();
    compile_source(src, name, target, CompileOptions::default(), &mut asm_bytes)
        .map_err(|err| format!("{name}: compile failed: {err}"))?;

    let dir = tempdir().map_err(|err| format!("{name}: tempdir failed: {err}"))?;
    let asm_path = dir.path().join("prog.s");
    let exe_path = dir.path().join("prog.exe");
    fs::write(&asm_path, &asm_bytes).map_err(|err| format!("{name}: write asm failed: {err}"))?;

    let driver = common::extract_section(src, "driver");
    let expected_stdout = common::extract_section(src, "output");

    let mut cc = Command::new(&toolchain.cc);
    cc.args(toolchain.cc_extra_args)
        .arg("-g")
        .arg("-o")
        .arg(&exe_path);

    // Match upstream tools/test.sh driverless handling by omitting driver.c when empty.
    if !driver.is_empty() {
        let drv_path = dir.path().join("driver.c");
        fs::write(&drv_path, &driver)
            .map_err(|err| format!("{name}: write driver.c failed: {err}"))?;
        cc.arg(&drv_path);
    }

    cc.arg(&asm_path).arg("-lpthread");

    let cc_out = cc
        .output()
        .map_err(|err| format!("{name}: failed to spawn '{}': {err}", toolchain.cc))?;
    if !cc_out.status.success() {
        let stderr = String::from_utf8_lossy(&cc_out.stderr);
        let stdout = String::from_utf8_lossy(&cc_out.stdout);
        return Err(format!(
            "{name}: cross cc failed ({:?}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
            cc_out.status.code()
        ));
    }

    let run_out = Command::new(&toolchain.qemu)
        .arg(&exe_path)
        .args(["a", "b", "c"])
        .output()
        .map_err(|err| format!("{name}: failed to spawn '{}': {err}", toolchain.qemu))?;
    let actual_stdout = String::from_utf8(run_out.stdout)
        .map_err(|err| format!("{name}: binary emitted non-UTF-8 stdout: {err}"))?;

    common::check_run_outcome(&expected_stdout, run_out.status.code(), &actual_stdout)
        .map_err(|err| format!("{name}: {err}"))?;
    Ok(actual_stdout)
}

fn run_fixtures_cross_parallel(
    fixtures: &[(String, String)],
    target: TargetKind,
    toolchain: &CrossToolchain,
) -> Vec<(String, Result<String, String>)> {
    if fixtures.is_empty() {
        return Vec::new();
    }
    let workers = thread::available_parallelism()
        .map(usize::from)
        .unwrap_or(4)
        .clamp(1, fixtures.len());
    let chunk_size = fixtures.len().div_ceil(workers);

    thread::scope(|scope| {
        let handles = fixtures
            .chunks(chunk_size)
            .map(|chunk| {
                scope.spawn(move || {
                    chunk
                        .iter()
                        .map(|(name, src)| {
                            (
                                name.clone(),
                                run_fixture_cross(name, src, target, toolchain),
                            )
                        })
                        .collect_vec()
                })
            })
            .collect_vec();

        handles
            .into_iter()
            .flat_map(|handle| handle.join().expect("worker thread must not panic"))
            .collect_vec()
    })
}

fn assert_cross_corpus(
    target: TargetKind,
    toolchain: &CrossToolchain,
    expected_active_count: usize,
    expected_skipped: &[&str],
) {
    let fixtures = collect_active_fixtures();
    let (skipped, active): (Vec<_>, Vec<_>) = fixtures
        .into_iter()
        .partition(|(_, src)| common::is_skipped(src, target.name()));

    let skipped_names = skipped.into_iter().map(|(name, _)| name).collect_vec();
    let expected_skipped_names = expected_skipped
        .iter()
        .map(|s| (*s).to_string())
        .collect_vec();
    assert_eq!(
        (active.len(), skipped_names),
        (expected_active_count, expected_skipped_names)
    );

    let driverless_active = active
        .iter()
        .filter(|(_, src)| common::extract_section(src, "driver").is_empty())
        .map(|(name, _)| name.clone())
        .collect_vec();
    assert_eq!(driverless_active, expected_driverless_linux());

    let failures = run_fixtures_cross_parallel(&active, target, toolchain)
        .into_iter()
        .filter_map(|(_, outcome)| outcome.err())
        .collect_vec();
    assert_eq!(failures, Vec::<String>::new());
}

fn assert_cross_planted_failure(target: TargetKind, toolchain: &CrossToolchain) {
    let dir = common::fixture_dir();
    let echo_src = fs::read_to_string(dir.join("echo.ssa")).expect("echo.ssa fixture must exist");
    let puts10_src =
        fs::read_to_string(dir.join("puts10.ssa")).expect("puts10.ssa fixture must exist");
    let mutated_puts10_src = puts10_src.replacen("# 3\n", "# WRONG\n", 1);
    assert_ne!(mutated_puts10_src, puts10_src);

    let nonzero_exit_src = concat!(
        "export function w $main() {\n",
        "@start\n",
        "\tret 7\n",
        "}\n",
    );

    let batch = vec![
        ("echo.ssa".to_string(), echo_src),
        ("puts10.ssa".to_string(), mutated_puts10_src),
        ("planted_exit.ssa".to_string(), nonzero_exit_src.to_string()),
    ];

    let failures = run_fixtures_cross_parallel(&batch, target, toolchain)
        .into_iter()
        .filter_map(|(_, outcome)| outcome.err())
        .collect_vec();
    assert_eq!(
        failures,
        vec![
            concat!(
                "puts10.ssa: stdout mismatch:\n",
                "expected:\n",
                "0\n1\n2\nWRONG\n4\n5\n6\n7\n8\n9\n",
                "\nactual:\n",
                "0\n1\n2\n3\n4\n5\n6\n7\n8\n9\n",
            )
            .to_string(),
            "planted_exit.ssa: expected exit status 0, got Some(7)".to_string(),
        ]
    );
}

#[test]
fn cross_amd64_sysv_59_of_59() {
    let toolchain = CrossToolchain {
        cc: require_env(&["QBE_CROSS_AMD64_CC"]),
        qemu: require_env(&["QBE_QEMU_X86_64"]),
        cc_extra_args: &[],
    };
    assert_cross_corpus(TargetKind::Amd64Sysv, &toolchain, 59, &[]);
}

#[test]
fn cross_amd64_sysv_59_of_59_planted_failure_must_fail() {
    let toolchain = CrossToolchain {
        cc: require_env(&["QBE_CROSS_AMD64_CC"]),
        qemu: require_env(&["QBE_QEMU_X86_64"]),
        cc_extra_args: &[],
    };
    assert_cross_planted_failure(TargetKind::Amd64Sysv, &toolchain);
}

#[test]
fn cross_rv64_58_of_58_plus_3_lp64d_boundary() {
    let cc = require_env(&["QBE_CROSS_RV64_CC"]);
    let qemu = require_env(&["QBE_QEMU_RV64", "QBE_QEMU_RISCV64"]);

    let corpus_toolchain = CrossToolchain {
        cc: cc.clone(),
        qemu: qemu.clone(),
        cc_extra_args: &[],
    };
    assert_cross_corpus(TargetKind::Rv64, &corpus_toolchain, 58, &["dark.ssa"]);

    // Compile C callers at -O2 to exercise optimized LP64D call-site codegen without local stack spills.
    let lp64d_toolchain = CrossToolchain {
        cc,
        qemu,
        cc_extra_args: &["-O2"],
    };
    let lp64d_fixtures = collect_rv64_lp64d_extensions();
    let lp64d_names = lp64d_fixtures
        .iter()
        .map(|(name, _)| name.clone())
        .collect_vec();
    assert_eq!(
        lp64d_names,
        vec![
            "rv64_lp64d_d1_8th.ssa".to_string(),
            "rv64_lp64d_dd_7th8th.ssa".to_string(),
            "rv64_lp64d_fl_8th.ssa".to_string(),
        ]
    );

    let lp64d_outcomes =
        run_fixtures_cross_parallel(&lp64d_fixtures, TargetKind::Rv64, &lp64d_toolchain);
    assert_eq!(
        lp64d_outcomes,
        vec![
            (
                "rv64_lp64d_d1_8th.ssa".to_string(),
                Ok("50.0\n".to_string()),
            ),
            (
                "rv64_lp64d_dd_7th8th.ssa".to_string(),
                Ok("37.0\n".to_string()),
            ),
            ("rv64_lp64d_fl_8th.ssa".to_string(), Ok("126\n".to_string())),
        ]
    );
}

#[test]
fn cross_rv64_58_of_58_plus_3_lp64d_boundary_planted_failure_must_fail() {
    let cc = require_env(&["QBE_CROSS_RV64_CC"]);
    let qemu = require_env(&["QBE_QEMU_RV64", "QBE_QEMU_RISCV64"]);

    let corpus_toolchain = CrossToolchain {
        cc: cc.clone(),
        qemu: qemu.clone(),
        cc_extra_args: &[],
    };
    assert_cross_planted_failure(TargetKind::Rv64, &corpus_toolchain);

    let lp64d_toolchain = CrossToolchain {
        cc,
        qemu,
        cc_extra_args: &["-O2"],
    };
    let fl_src = fs::read_to_string(extensions_dir().join("rv64_lp64d_fl_8th.ssa"))
        .expect("rv64_lp64d_fl_8th.ssa extension must exist");
    let mutated_fl_src = fl_src.replacen("# 126\n", "# 999\n", 1);
    assert_ne!(mutated_fl_src, fl_src);

    let lp64d_outcome = run_fixture_cross(
        "rv64_lp64d_fl_8th.ssa",
        &mutated_fl_src,
        TargetKind::Rv64,
        &lp64d_toolchain,
    );
    assert_eq!(
        lp64d_outcome,
        Err(concat!(
            "rv64_lp64d_fl_8th.ssa: stdout mismatch:\n",
            "expected:\n",
            "999\n",
            "\nactual:\n",
            "126\n",
        )
        .to_string())
    );
}

#[test]
fn cross_arm64_58_of_58() {
    let toolchain = CrossToolchain {
        cc: require_env(&["QBE_CROSS_ARM64_CC"]),
        qemu: require_env(&["QBE_QEMU_AARCH64"]),
        cc_extra_args: &[],
    };
    assert_cross_corpus(TargetKind::Arm64, &toolchain, 58, &["dark.ssa"]);
}

#[test]
fn cross_arm64_58_of_58_planted_failure_must_fail() {
    let toolchain = CrossToolchain {
        cc: require_env(&["QBE_CROSS_ARM64_CC"]),
        qemu: require_env(&["QBE_QEMU_AARCH64"]),
        cc_extra_args: &[],
    };
    assert_cross_planted_failure(TargetKind::Arm64, &toolchain);
}
