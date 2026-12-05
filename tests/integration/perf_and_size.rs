#[path = "common.rs"]
mod common;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;
use std::time::{Duration, Instant};

use itertools::Itertools;
use qbe_driver::{CompileOptions, TargetKind, compile_source};
use tempfile::{TempDir, tempdir};

const UPSTREAM_QBE_DIR: &str = "/home/smunix/Projects/oss/c/qbe";
const BENCH_RUNS: usize = 3;
const MIN_SLOW_QBE_ASM_INSNS: usize = 15_000;

// Serialize benchmark tests so latency measurements never contend under default cargo test threads.
static BENCH_LOCK: Mutex<()> = Mutex::new(());

const RELEASE_LIMIT_ARM64_SECS: f64 = 0.406;
const RELEASE_LIMIT_AMD64_SECS: f64 = 0.229;
const RELEASE_LIMIT_RV64_SECS: f64 = 2.0;
const DEBUG_LIMIT_ALL_TARGETS_SECS: f64 = 10.0;

const ARM64_AGGREGATE_SIZE_RATIO_CAP: f64 = 1.15;
const ARM64_PER_TEST_SIZE_RATIO_CAP: f64 = 1.35;

const UPSTREAM_QBE_SOURCES: &[&str] = &[
    "main.c",
    "util.c",
    "parse.c",
    "abi.c",
    "cfg.c",
    "mem.c",
    "ssa.c",
    "alias.c",
    "load.c",
    "copy.c",
    "fold.c",
    "gvn.c",
    "gcm.c",
    "simpl.c",
    "ifopt.c",
    "live.c",
    "spill.c",
    "rega.c",
    "emit.c",
    "amd64/targ.c",
    "amd64/sysv.c",
    "amd64/isel.c",
    "amd64/emit.c",
    "amd64/winabi.c",
    "arm64/targ.c",
    "arm64/abi.c",
    "arm64/isel.c",
    "arm64/emit.c",
    "rv64/targ.c",
    "rv64/abi.c",
    "rv64/isel.c",
    "rv64/emit.c",
];

struct RefQbe {
    bin: PathBuf,
    _tempdir: Option<TempDir>,
}

struct TargetTiming {
    target: TargetKind,
    runs: Vec<Duration>,
    min: Duration,
    median: Duration,
    max: Duration,
    limit_secs: f64,
    asm_bytes: usize,
    asm_insns: usize,
}

struct ParityRow {
    name: String,
    rs_insns: usize,
    c_insns: usize,
    ratio: f64,
}

fn build_out_of_tree_c_qbe(upstream_dir: &Path) -> Result<RefQbe, String> {
    let dir = tempdir().map_err(|err| format!("failed to create tempdir for C QBE: {err}"))?;
    let config_h = dir.path().join("config.h");
    fs::write(&config_h, "#define Deftgt T_arm64\n")
        .map_err(|err| format!("failed to write {}: {err}", config_h.display()))?;

    let out_bin = dir.path().join("qbe");
    let cc_bin = std::env::var("CC")
        .ok()
        .map(|val| val.trim().to_string())
        .filter(|val| !val.is_empty())
        .unwrap_or_else(|| "cc".to_string());

    // Build out-of-tree into a temporary directory so the upstream C QBE checkout stays clean.
    let src_paths = UPSTREAM_QBE_SOURCES
        .iter()
        .map(|rel| upstream_dir.join(rel))
        .collect_vec();

    let output = Command::new(&cc_bin)
        .arg("-std=c99")
        .arg("-O2")
        .arg("-I")
        .arg(dir.path())
        .arg("-I")
        .arg(upstream_dir)
        .arg("-o")
        .arg(&out_bin)
        .args(&src_paths)
        .output()
        .map_err(|err| format!("failed to spawn '{cc_bin}' to build C QBE: {err}"))?;

    if !output.status.success() {
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!(
            "failed to compile out-of-tree C QBE ({:?}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
            output.status.code()
        ));
    }

    Ok(RefQbe {
        bin: out_bin,
        _tempdir: Some(dir),
    })
}

fn resolve_upstream_qbe_dir() -> PathBuf {
    std::env::var("QBE_UPSTREAM_DIR")
        .ok()
        .map(|val| val.trim().to_string())
        .filter(|val| !val.is_empty())
        .map_or_else(|| PathBuf::from(UPSTREAM_QBE_DIR), PathBuf::from)
}

fn resolve_reference_qbe_optional() -> Option<RefQbe> {
    if let Some(trimmed) = std::env::var("QBE_REF_BIN")
        .ok()
        .map(|val| val.trim().to_string())
        .filter(|val| !val.is_empty())
    {
        let bin = PathBuf::from(trimmed);
        assert!(
            bin.is_file(),
            "QBE_REF_BIN points to missing executable: {}",
            bin.display()
        );
        return Some(RefQbe {
            bin,
            _tempdir: None,
        });
    }

    let upstream_dir = resolve_upstream_qbe_dir();
    if upstream_dir.is_dir() {
        let built = build_out_of_tree_c_qbe(&upstream_dir)
            .unwrap_or_else(|err| panic!("out-of-tree C QBE build failed: {err}"));
        return Some(built);
    }

    None
}

fn resolve_reference_qbe_required() -> RefQbe {
    resolve_reference_qbe_optional().unwrap_or_else(|| {
        let upstream_dir = resolve_upstream_qbe_dir();
        panic!(
            "QBE_REF_BIN unset and {} unavailable — refusing to silently skip asm-size parity",
            upstream_dir.display()
        )
    })
}

fn is_instruction_line(line: &str) -> bool {
    let trimmed = line.trim();
    !trimmed.is_empty()
        && !trimmed.starts_with("//")
        && !trimmed.starts_with('#')
        && !trimmed.starts_with("/*")
        && !trimmed.starts_with('.')
        && !trimmed.ends_with(':')
}

fn count_instruction_lines(asm: &str) -> usize {
    asm.lines().filter(|line| is_instruction_line(line)).count()
}

fn extract_ir_function_names(src: &str) -> Vec<String> {
    src.lines()
        .filter_map(|line| {
            let trimmed = line.trim_start();
            let after_fn = trimmed
                .strip_prefix("export function ")
                .or_else(|| trimmed.strip_prefix("function "))?;
            let (_, after_dollar) = after_fn.split_once('$')?;
            let (name, _) = after_dollar.split_once('(')?;
            Some(name.trim().to_string())
        })
        .collect_vec()
}

fn extract_emitted_function_names(asm: &str) -> Vec<String> {
    asm.lines()
        .filter_map(|line| {
            let inner = line.trim().strip_prefix("/* end function ")?;
            let name = inner.strip_suffix(" */")?;
            Some(name.to_string())
        })
        .collect_vec()
}

fn duration_stats(runs: &[Duration]) -> (Duration, Duration, Duration) {
    let sorted = runs.iter().copied().sorted().collect_vec();
    let min = sorted[0];
    let median = sorted[sorted.len() / 2];
    let max = sorted[sorted.len() - 1];
    (min, median, max)
}

fn latency_limit_secs(target: TargetKind) -> f64 {
    if cfg!(debug_assertions) {
        DEBUG_LIMIT_ALL_TARGETS_SECS
    } else {
        match target {
            TargetKind::Arm64 | TargetKind::Arm64Apple => RELEASE_LIMIT_ARM64_SECS,
            TargetKind::Amd64Sysv | TargetKind::Amd64Apple | TargetKind::Amd64Win => {
                RELEASE_LIMIT_AMD64_SECS
            }
            TargetKind::Rv64 => RELEASE_LIMIT_RV64_SECS,
        }
    }
}

fn measure_qbe_rs_slow(
    src: &str,
    expected_fn_names: &[String],
    target: TargetKind,
) -> TargetTiming {
    let measured = (0..BENCH_RUNS)
        .map(|run_idx| {
            let mut out = Vec::new();
            let started = Instant::now();
            compile_source(
                src,
                "_slow.qbe",
                target,
                CompileOptions::default(),
                &mut out,
            )
            .unwrap_or_else(|err| {
                panic!(
                    "qbe-rs failed compiling _slow.qbe for {} on run {}: {err}",
                    target.name(),
                    run_idx + 1
                )
            });
            let elapsed = started.elapsed();
            let asm = String::from_utf8(out).unwrap_or_else(|err| {
                panic!(
                    "qbe-rs emitted non-UTF-8 asm for {} on run {}: {err}",
                    target.name(),
                    run_idx + 1
                )
            });
            (elapsed, asm)
        })
        .collect_vec();

    assert!(
        measured.iter().map(|(_, asm)| asm).all_equal(),
        "qbe-rs produced nondeterministic assembly across repeated runs for {}",
        target.name()
    );

    let first_asm = &measured[0].1;
    let emitted_fn_names = extract_emitted_function_names(first_asm);
    assert_eq!(
        emitted_fn_names,
        expected_fn_names,
        "emitted function marker list mismatch for {}",
        target.name()
    );

    let asm_insns = count_instruction_lines(first_asm);
    assert!(
        asm_insns >= MIN_SLOW_QBE_ASM_INSNS,
        "expected >= {MIN_SLOW_QBE_ASM_INSNS} executable instructions in _slow.qbe output for {}, got {asm_insns}",
        target.name()
    );

    let runs = measured.iter().map(|(dur, _)| *dur).collect_vec();
    let (min, median, max) = duration_stats(&runs);

    TargetTiming {
        target,
        runs,
        min,
        median,
        max,
        limit_secs: latency_limit_secs(target),
        asm_bytes: first_asm.len(),
        asm_insns,
    }
}

fn report_c_qbe_slow_baselines(slow_path: &Path, rs_timings: &[TargetTiming]) {
    let Some(ref_qbe) = resolve_reference_qbe_optional() else {
        let upstream_dir = resolve_upstream_qbe_dir();
        println!(
            "\n[c-qbe baseline] skipped (no QBE_REF_BIN and {} absent)",
            upstream_dir.display()
        );
        return;
    };

    let ref_label = if ref_qbe._tempdir.is_some() {
        "C QBE -O2 (out-of-tree subprocess)"
    } else {
        "QBE_REF_BIN (subprocess)"
    };
    println!("\n=== _slow.qbe Same-Machine Baseline: qbe-rs (in-process) vs {ref_label} ===");
    rs_timings.iter().for_each(|rs| {
        let target_name = rs.target.name();
        let outcomes = (0..BENCH_RUNS)
            .map(|_| {
                let started = Instant::now();
                let output = Command::new(&ref_qbe.bin)
                    .arg("-t")
                    .arg(target_name)
                    .arg(slow_path)
                    .output()
                    .unwrap_or_else(|err| {
                        panic!("failed to spawn C QBE {}: {err}", ref_qbe.bin.display())
                    });
                (started.elapsed(), output)
            })
            .collect_vec();

        if let Some((_, failed)) = outcomes.iter().find(|(_, out)| !out.status.success()) {
            let stderr = String::from_utf8_lossy(&failed.stderr);
            if rs.target == TargetKind::Rv64 {
                assert_eq!(
                    failed.status.code(),
                    None,
                    "expected C QBE rv64 die() signal abort, got exit status {:?} (stderr: {})",
                    failed.status.code(),
                    stderr.trim()
                );
                let trimmed = stderr.trim_end_matches('\n');
                if ref_qbe._tempdir.is_some() {
                    let expected = format!(
                        "{}: dying: unimplemented",
                        resolve_upstream_qbe_dir().join("rv64/emit.c").display()
                    );
                    assert_eq!(
                        trimmed, expected,
                        "C QBE failed on rv64 with unexpected stderr"
                    );
                } else {
                    let file_path = trimmed.strip_suffix(": dying: unimplemented").unwrap_or_else(
                        || {
                            panic!(
                                "C QBE failed on rv64 with unexpected stderr (status={:?}): {trimmed}",
                                failed.status.code()
                            )
                        },
                    );
                    assert!(
                        !file_path.bytes().any(|b| b == b'\n' || b == b'\r')
                            && Path::new(file_path).ends_with(Path::new("rv64/emit.c")),
                        "C QBE rv64 abort originated from unexpected source path: {trimmed}"
                    );
                }
                println!(
                    "{target_name:<12} C QBE known rv64/emit.c failure (status={:?}): {}",
                    failed.status.code(),
                    trimmed
                );
                return;
            }
            panic!(
                "C QBE unexpectedly failed on {target_name} (status={:?}): {}",
                failed.status.code(),
                stderr.trim()
            );
        }

        let c_runs = outcomes.iter().map(|(dur, _)| *dur).collect_vec();
        let (c_min, c_med, c_max) = duration_stats(&c_runs);
        let c_asm = String::from_utf8_lossy(&outcomes[0].1.stdout);
        let c_insns = count_instruction_lines(&c_asm);
        assert!(
            c_insns > 0,
            "C QBE emitted zero instructions for _slow.qbe on {target_name}"
        );
        let med_ratio = rs.median.as_secs_f64() / c_med.as_secs_f64();
        let insn_ratio = rs.asm_insns as f64 / c_insns as f64;
        println!(
            "{target_name:<12} c_min={:.4}s c_med={:.4}s c_max={:.4}s | qbe-rs/c_med={med_ratio:.2}x | c_insns={c_insns} qbe-rs_insns={} ({insn_ratio:.3}x)",
            c_min.as_secs_f64(),
            c_med.as_secs_f64(),
            c_max.as_secs_f64(),
            rs.asm_insns,
        );
    });
}

fn collect_active_arm64_fixtures() -> (Vec<(String, PathBuf, String)>, Vec<String>) {
    let dir = common::fixture_dir();
    let entries = fs::read_dir(&dir)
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
            let path = dir.join(&name);
            let src = fs::read_to_string(&path)
                .unwrap_or_else(|err| panic!("failed to read {}: {err}", path.display()));
            (name, path, src)
        })
        .collect_vec();

    let (skipped, active): (Vec<_>, Vec<_>) = entries
        .into_iter()
        .partition(|(_, _, src)| common::is_skipped(src, TargetKind::Arm64.name()));

    let skipped_names = skipped.into_iter().map(|(name, _, _)| name).collect_vec();
    (active, skipped_names)
}

#[test]
fn bench_slow_qbe_latency_all_targets() {
    let _serial = BENCH_LOCK.lock().unwrap_or_else(|err| err.into_inner());
    let slow_path = common::fixture_dir().join("_slow.qbe");
    let src = fs::read_to_string(&slow_path)
        .unwrap_or_else(|err| panic!("failed to read {}: {err}", slow_path.display()));

    let line_count = src.lines().count();
    assert_eq!(line_count, 35_762, "unexpected line count for _slow.qbe");

    let expected_fn_names = extract_ir_function_names(&src);
    assert_eq!(
        expected_fn_names.len(),
        105,
        "unexpected function count in _slow.qbe"
    );

    let profile = if cfg!(debug_assertions) {
        "debug"
    } else {
        "release"
    };

    let timings = TargetKind::ALL
        .into_iter()
        .map(|target| measure_qbe_rs_slow(&src, &expected_fn_names, target))
        .collect_vec();

    println!(
        "\n=== qbe-rs _slow.qbe Latency ({profile}, {line_count} lines, {} fns, {BENCH_RUNS} runs/target) ===",
        expected_fn_names.len()
    );
    println!(
        "{:<12} {:>9} {:>9} {:>9} {:>9} {:>9} {:>9} {:>9} {:>10} {:>10}",
        "target", "run1", "run2", "run3", "min", "median", "max", "limit", "insns", "bytes"
    );
    timings.iter().for_each(|t| {
        println!(
            "{:<12} {:>8.4}s {:>8.4}s {:>8.4}s {:>8.4}s {:>8.4}s {:>8.4}s {:>8.3}s {:>10} {:>10}",
            t.target.name(),
            t.runs[0].as_secs_f64(),
            t.runs[1].as_secs_f64(),
            t.runs[2].as_secs_f64(),
            t.min.as_secs_f64(),
            t.median.as_secs_f64(),
            t.max.as_secs_f64(),
            t.limit_secs,
            t.asm_insns,
            t.asm_bytes,
        );
    });

    if cfg!(not(debug_assertions)) {
        report_c_qbe_slow_baselines(&slow_path, &timings);
    }

    let breaches = timings
        .iter()
        .filter(|t| t.median.as_secs_f64() > t.limit_secs)
        .map(|t| {
            format!(
                "{} ({profile}): median {:.4}s > limit {:.3}s (min={:.4}s, max={:.4}s)",
                t.target.name(),
                t.median.as_secs_f64(),
                t.limit_secs,
                t.min.as_secs_f64(),
                t.max.as_secs_f64(),
            )
        })
        .collect_vec();

    assert!(
        breaches.is_empty(),
        "_slow.qbe latency budget breached:\n{}",
        breaches.iter().join("\n")
    );
}

#[test]
fn bench_arm64_asm_instruction_count_parity() {
    let _serial = BENCH_LOCK.lock().unwrap_or_else(|err| err.into_inner());
    let ref_qbe = resolve_reference_qbe_required();
    let (active, skipped_names) = collect_active_arm64_fixtures();

    assert_eq!(
        (active.len(), skipped_names),
        (58, vec!["dark.ssa".to_string()]),
        "unexpected arm64 active/skipped fixture inventory"
    );

    let rows = active
        .iter()
        .map(|(name, path, src)| {
            let mut rs_out = Vec::new();
            compile_source(
                src,
                name,
                TargetKind::Arm64,
                CompileOptions::default(),
                &mut rs_out,
            )
            .unwrap_or_else(|err| panic!("qbe-rs failed compiling {name} for arm64: {err}"));
            let rs_asm = String::from_utf8(rs_out)
                .unwrap_or_else(|err| panic!("qbe-rs emitted non-UTF-8 asm for {name}: {err}"));
            let rs_insns = count_instruction_lines(&rs_asm);

            let c_output = Command::new(&ref_qbe.bin)
                .arg("-t")
                .arg("arm64")
                .arg(path)
                .output()
                .unwrap_or_else(|err| {
                    panic!(
                        "failed to run reference C QBE {} on {name}: {err}",
                        ref_qbe.bin.display()
                    )
                });
            assert!(
                c_output.status.success(),
                "reference C QBE failed on {name} ({:?}):\n{}",
                c_output.status.code(),
                String::from_utf8_lossy(&c_output.stderr)
            );
            let c_asm = String::from_utf8(c_output.stdout).unwrap_or_else(|err| {
                panic!("reference C QBE emitted non-UTF-8 for {name}: {err}")
            });
            let c_insns = count_instruction_lines(&c_asm);

            assert!(
                rs_insns > 0 && c_insns > 0,
                "fixture {name} yielded zero instructions (qbe-rs={rs_insns}, c-qbe={c_insns})"
            );

            ParityRow {
                name: name.clone(),
                rs_insns,
                c_insns,
                ratio: rs_insns as f64 / c_insns as f64,
            }
        })
        .collect_vec();

    let total_rs_insns: usize = rows.iter().map(|r| r.rs_insns).sum();
    let total_c_insns: usize = rows.iter().map(|r| r.c_insns).sum();
    let aggregate_ratio = total_rs_insns as f64 / total_c_insns as f64;

    let sorted_by_ratio = rows
        .iter()
        .sorted_by(|a, b| {
            a.ratio
                .total_cmp(&b.ratio)
                .then_with(|| a.name.cmp(&b.name))
        })
        .collect_vec();

    let min_row = sorted_by_ratio[0];
    let max_row = sorted_by_ratio[sorted_by_ratio.len() - 1];
    let mid = sorted_by_ratio.len() / 2;
    let median_ratio = if sorted_by_ratio.len().is_multiple_of(2) {
        f64::midpoint(sorted_by_ratio[mid - 1].ratio, sorted_by_ratio[mid].ratio)
    } else {
        sorted_by_ratio[mid].ratio
    };

    println!("\n=== arm64 Assembly Instruction-Count Parity (qbe-rs vs C QBE) ===");
    println!(
        "{:<18} {:>8} {:>8} {:>9}",
        "fixture", "qbe-rs", "c-qbe", "ratio"
    );
    rows.iter().for_each(|r| {
        println!(
            "{:<18} {:>8} {:>8} {:>8.4}x",
            r.name, r.rs_insns, r.c_insns, r.ratio
        );
    });

    println!(
        "\nAGGREGATE ({} fixtures): qbe-rs={total_rs_insns} insns, c-qbe={total_c_insns} insns, ratio={aggregate_ratio:.4}x (cap <= {ARM64_AGGREGATE_SIZE_RATIO_CAP:.2}x)",
        rows.len()
    );
    println!(
        "PER-TEST RATIO: min={:.4}x ({}), median={median_ratio:.4}x, max={:.4}x ({}) (cap <= {ARM64_PER_TEST_SIZE_RATIO_CAP:.2}x)",
        min_row.ratio, min_row.name, max_row.ratio, max_row.name
    );

    println!("TOP-5 HIGHEST-RATIO FIXTURES:");
    sorted_by_ratio
        .iter()
        .rev()
        .take(5)
        .enumerate()
        .for_each(|(idx, r)| {
            println!(
                "  {}. {:<18} qbe-rs={:>5} c-qbe={:>5} ratio={:.4}x",
                idx + 1,
                r.name,
                r.rs_insns,
                r.c_insns,
                r.ratio
            );
        });

    assert!(
        aggregate_ratio <= ARM64_AGGREGATE_SIZE_RATIO_CAP,
        "arm64 aggregate asm instruction-count ratio {aggregate_ratio:.4}x exceeds cap {ARM64_AGGREGATE_SIZE_RATIO_CAP:.2}x (qbe-rs={total_rs_insns}, c-qbe={total_c_insns})"
    );

    let per_test_breaches = rows
        .iter()
        .filter(|r| r.ratio > ARM64_PER_TEST_SIZE_RATIO_CAP)
        .map(|r| {
            format!(
                "{}: qbe-rs={} vs c-qbe={} ({:.4}x > {:.2}x)",
                r.name, r.rs_insns, r.c_insns, r.ratio, ARM64_PER_TEST_SIZE_RATIO_CAP
            )
        })
        .collect_vec();

    assert!(
        per_test_breaches.is_empty(),
        "arm64 per-test asm instruction-count ratio cap breached:\n{}",
        per_test_breaches.iter().join("\n")
    );
}
