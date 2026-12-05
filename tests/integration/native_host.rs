#[path = "common.rs"]
mod common;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::thread;

use itertools::Itertools;
use qbe_driver::{CompileOptions, TargetKind, compile_source};
use tempfile::tempdir;

const UPSTREAM_QBE_DIR: &str = "/home/smunix/Projects/oss/c/qbe";
const UPSTREAM_TMP_PREFIX: &str = "qbe.zzzz";

fn cleanup_upstream_tmp_files() {
    let tmp_dir = Path::new("/tmp");
    if let Ok(entries) = fs::read_dir(tmp_dir) {
        entries.flatten().for_each(|entry| {
            let is_qbe_tmp = entry
                .file_name()
                .to_str()
                .is_some_and(|name| name.starts_with(UPSTREAM_TMP_PREFIX));
            if is_qbe_tmp {
                let _ = fs::remove_file(entry.path());
            }
        });
    }
}

struct UpstreamTmpCleanupGuard;

impl UpstreamTmpCleanupGuard {
    fn new() -> Self {
        cleanup_upstream_tmp_files();
        Self
    }
}

impl Drop for UpstreamTmpCleanupGuard {
    fn drop(&mut self) {
        cleanup_upstream_tmp_files();
    }
}

fn remaining_upstream_tmp_files() -> Vec<String> {
    fs::read_dir(Path::new("/tmp"))
        .expect("/tmp must be readable")
        .flatten()
        .filter_map(|entry| {
            let name = entry.file_name().into_string().ok()?;
            name.starts_with(UPSTREAM_TMP_PREFIX).then_some(name)
        })
        .sorted()
        .collect_vec()
}

fn expected_host_skip_inventory(host: TargetKind) -> (usize, Vec<String>) {
    match host {
        TargetKind::Arm64 | TargetKind::Arm64Apple | TargetKind::Rv64 => {
            (58, vec!["dark.ssa".to_string()])
        }
        TargetKind::Amd64Sysv | TargetKind::Amd64Apple => (59, Vec::new()),
        TargetKind::Amd64Win => (
            56,
            vec![
                "conaddr.ssa".to_string(),
                "dark.ssa".to_string(),
                "tls.ssa".to_string(),
            ],
        ),
    }
}

fn run_fixture_on_host(name: &str, src: &str, host: TargetKind) -> Result<(), String> {
    let mut asm_bytes = Vec::new();
    compile_source(src, name, host, CompileOptions::default(), &mut asm_bytes)
        .map_err(|err| format!("{name}: compile failed: {err}"))?;

    let dir = tempdir().map_err(|err| format!("{name}: tempdir failed: {err}"))?;
    let asm_path = dir.path().join("prog.s");
    let exe_path = dir.path().join("prog.exe");
    fs::write(&asm_path, &asm_bytes).map_err(|err| format!("{name}: write asm failed: {err}"))?;

    let driver = common::extract_section(src, "driver");
    let expected_stdout = common::extract_section(src, "output");

    let cc_bin = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    let mut cc = Command::new(&cc_bin);
    cc.arg("-g").arg("-o").arg(&exe_path);

    // Match upstream tools/test.sh driverless test handling by omitting driver.c when empty.
    if !driver.is_empty() {
        let drv_path = dir.path().join("driver.c");
        fs::write(&drv_path, &driver)
            .map_err(|err| format!("{name}: write driver.c failed: {err}"))?;
        cc.arg(&drv_path);
    }

    cc.arg(&asm_path);

    if cfg!(target_os = "linux") {
        cc.arg("-lpthread");
    }

    let cc_out = cc
        .output()
        .map_err(|err| format!("{name}: failed to spawn '{cc_bin}': {err}"))?;
    if !cc_out.status.success() {
        let stderr = String::from_utf8_lossy(&cc_out.stderr);
        let stdout = String::from_utf8_lossy(&cc_out.stdout);
        return Err(format!(
            "{name}: cc failed ({:?}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
            cc_out.status.code()
        ));
    }

    let run_out = Command::new(&exe_path)
        .args(["a", "b", "c"])
        .output()
        .map_err(|err| format!("{name}: failed to execute compiled binary: {err}"))?;
    let actual_stdout = String::from_utf8(run_out.stdout)
        .map_err(|err| format!("{name}: binary emitted non-UTF-8 stdout: {err}"))?;

    common::check_run_outcome(&expected_stdout, run_out.status.code(), &actual_stdout)
        .map_err(|err| format!("{name}: {err}"))
}

fn run_fixtures_parallel(fixtures: &[(String, String)], host: TargetKind) -> Vec<String> {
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
                        .filter_map(|(name, src)| run_fixture_on_host(name, src, host).err())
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

#[test]
fn host_native_corpus_parity() {
    let host = TargetKind::default_for_host();
    let fixtures = collect_active_fixtures();

    let (skipped, active): (Vec<_>, Vec<_>) = fixtures
        .into_iter()
        .partition(|(_, src)| common::is_skipped(src, host.name()));

    let skipped_names = skipped.into_iter().map(|(name, _)| name).collect_vec();
    let (expected_active_count, expected_skipped_names) = expected_host_skip_inventory(host);
    assert_eq!(
        (active.len(), skipped_names),
        (expected_active_count, expected_skipped_names)
    );

    let driverless_active = active
        .iter()
        .filter(|(_, src)| common::extract_section(src, "driver").is_empty())
        .map(|(name, _)| name.clone())
        .collect_vec();
    let expected_driverless = [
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
    .filter(|name| !(host == TargetKind::Amd64Win && *name == "tls.ssa"))
    .map(str::to_string)
    .collect_vec();
    assert_eq!(driverless_active, expected_driverless);

    let failures = run_fixtures_parallel(&active, host);
    assert_eq!(failures, Vec::<String>::new());
}

#[test]
fn harness_planted_failure_must_fail() {
    let host = TargetKind::default_for_host();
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

    let failures = run_fixtures_parallel(&batch, host);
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

fn resolve_upstream_qbe_dir() -> PathBuf {
    std::env::var("QBE_UPSTREAM_DIR")
        .ok()
        .map(|val| val.trim().to_string())
        .filter(|val| !val.is_empty())
        .map_or_else(|| PathBuf::from(UPSTREAM_QBE_DIR), PathBuf::from)
}

#[test]
fn drop_in_upstream_tools_test_sh_smoke() {
    let upstream_dir = resolve_upstream_qbe_dir();
    let script_path = upstream_dir.join("tools").join("test.sh");
    assert!(
        script_path.is_file(),
        "upstream test runner not found at {} (set QBE_UPSTREAM_DIR or skip drop_in_upstream_ explicitly)",
        script_path.display()
    );

    let guard = UpstreamTmpCleanupGuard::new();

    let output = Command::new(&script_path)
        .arg("all")
        .current_dir(&upstream_dir)
        .env("LC_ALL", "C")
        .env("bin", env!("CARGO_BIN_EXE_qbe"))
        .env_remove("TARGET")
        .env_remove("binref")
        .output()
        .unwrap_or_else(|err| panic!("failed to run {}: {err}", script_path.display()));

    let stdout = String::from_utf8(output.stdout).expect("tools/test.sh stdout must be UTF-8");
    let stderr = String::from_utf8(output.stderr).expect("tools/test.sh stderr must be UTF-8");

    assert_eq!(
        output.status.code(),
        Some(0),
        "tools/test.sh failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    let unexpected_stderr = stderr
        .lines()
        .filter(|line| !line.starts_with("clang: warning:"))
        .collect_vec();
    assert_eq!(unexpected_stderr, Vec::<&str>::new());

    let host = TargetKind::default_for_host();
    let expected_stdout = {
        let mut out = collect_active_fixtures()
            .into_iter()
            .filter(|(_, src)| !common::is_skipped(src, host.name()))
            .map(|(name, _)| format!("{:<45}[ok]\n", format!("{name}...")))
            .join("");
        out.push_str("\nAll is fine!\n");
        out
    };
    assert_eq!(stdout, expected_stdout);

    drop(guard);
    assert_eq!(remaining_upstream_tmp_files(), Vec::<String>::new());
}
