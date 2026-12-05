#[path = "common.rs"]
mod common;

use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

use itertools::Itertools;
use qbe_driver::{CompileOptions, TargetKind, compile_source};
use tempfile::tempdir;

fn extensions_dir() -> PathBuf {
    common::workspace_root().join("tests").join("extensions")
}

fn read_extension(name: &str) -> String {
    let path = extensions_dir().join(name);
    fs::read_to_string(&path)
        .unwrap_or_else(|err| panic!("failed to read extension {}: {err}", path.display()))
}

fn compile_to_asm(name: &str, src: &str, target: TargetKind) -> String {
    let mut out = Vec::new();
    compile_source(src, name, target, CompileOptions::default(), &mut out)
        .unwrap_or_else(|err| panic!("{name} failed to compile for {target}: {err}"));
    String::from_utf8(out).expect("emitted assembly must be valid UTF-8")
}

fn compile_and_run_extension_on_host(name: &str) -> String {
    let host = TargetKind::default_for_host();
    let src = read_extension(name);
    let asm = compile_to_asm(name, &src, host);
    let driver = common::extract_section(&src, "driver");
    let expected_output = common::extract_section(&src, "output");

    let dir = tempdir().expect("create tempdir for extension run");
    let asm_path = dir.path().join("ext.s");
    let exe_path = dir.path().join("ext.exe");
    fs::write(&asm_path, asm).expect("write extension assembly");

    let cc_bin = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    let mut cc = Command::new(&cc_bin);
    cc.arg("-g").arg("-o").arg(&exe_path);
    if !driver.is_empty() {
        let drv_path = dir.path().join("driver.c");
        fs::write(&drv_path, &driver).expect("write extension driver.c");
        cc.arg(&drv_path);
    }
    cc.arg(&asm_path);
    if cfg!(target_os = "linux") {
        cc.arg("-lpthread");
    }

    let cc_out = cc.output().expect("invoke C compiler for extension");
    assert_eq!(
        cc_out.status.code(),
        Some(0),
        "{name}: cc failed:\nstderr:\n{}",
        String::from_utf8_lossy(&cc_out.stderr)
    );

    let run_out = Command::new(&exe_path)
        .output()
        .expect("execute compiled extension binary");
    let actual_stdout =
        String::from_utf8(run_out.stdout).expect("extension binary stdout must be UTF-8");
    assert_eq!(
        common::check_run_outcome(&expected_output, run_out.status.code(), &actual_stdout),
        Ok(())
    );
    actual_stdout
}

#[cfg(target_os = "linux")]
fn peak_rss_kib() -> Option<u64> {
    // Read VmHWM instead of VmRSS to capture peak resident memory including mappings freed before return.
    let status = fs::read_to_string("/proc/self/status").ok()?;
    status.lines().find_map(|line| {
        let rest = line.strip_prefix("VmHWM:")?;
        rest.split_whitespace().next()?.parse::<u64>().ok()
    })
}

#[cfg(not(target_os = "linux"))]
fn peak_rss_kib(fixture: &std::path::Path, target: TargetKind) -> Option<u64> {
    // macOS `/usr/bin/time -l` reports child maximum resident set size in bytes.
    let out = Command::new("/usr/bin/time")
        .arg("-l")
        .arg(env!("CARGO_BIN_EXE_qbe"))
        .args(["-t", target.name()])
        .arg(fixture)
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let stderr = String::from_utf8(out.stderr).ok()?;
    stderr.lines().find_map(|line| {
        if !line.contains("maximum resident set size") {
            return None;
        }
        let raw = line.split_whitespace().next()?.parse::<u64>().ok()?;
        Some(if cfg!(target_os = "macos") {
            raw / 1024
        } else {
            raw
        })
    })
}

#[test]
fn ext_dbg_file_loc_emits_dwarf_directives_and_runs() {
    let src = read_extension("dbg_file_loc.ssa");
    let asm = compile_to_asm("dbg_file_loc.ssa", &src, TargetKind::Arm64);

    let dwarf_lines = asm
        .lines()
        .map(str::trim)
        .filter(|line| line.starts_with(".file ") || line.starts_with(".loc "))
        .collect_vec();
    assert_eq!(
        dwarf_lines,
        vec![".file 1 \"dbg_file_loc.c\"", ".loc 1 10 4", ".loc 1 11"]
    );

    assert_eq!(
        compile_and_run_extension_on_host("dbg_file_loc.ssa"),
        "42\n"
    );
}

#[test]
fn ext_common_data_emits_comm_and_runs() {
    let src = read_extension("common_data.ssa");
    let asm_arm64 = compile_to_asm("common_data.ssa", &src, TargetKind::Arm64);
    let comm_arm64 = asm_arm64
        .lines()
        .map(str::trim)
        .filter(|line| line.starts_with(".comm "))
        .collect_vec();
    assert_eq!(comm_arm64, vec![".comm comm_buf,16,8"]);
    let empty_fill_arm64 = asm_arm64
        .lines()
        .map(str::trim)
        .filter(|line| line.starts_with(".fill "))
        .collect_vec();
    assert_eq!(empty_fill_arm64, vec![".fill 0,1,0"]);

    let asm_apple = compile_to_asm("common_data.ssa", &src, TargetKind::Arm64Apple);
    let comm_apple = asm_apple
        .lines()
        .map(str::trim)
        .filter(|line| line.starts_with(".comm "))
        .collect_vec();
    assert_eq!(comm_apple, vec![".comm _comm_buf,16,8"]);

    assert_eq!(compile_and_run_extension_on_host("common_data.ssa"), "0\n");
}

#[test]
fn ext_alloc1_alloc2_compiles_all_targets_and_runs_on_host() {
    let src = read_extension("alloc1_alloc2.ssa");
    let compiled_targets = TargetKind::ALL
        .into_iter()
        .map(|target| {
            let asm = compile_to_asm("alloc1_alloc2.ssa", &src, target);
            let globls = asm
                .lines()
                .map(str::trim)
                .filter(|line| line.starts_with(".globl "))
                .map(str::to_string)
                .collect_vec();
            (target, globls)
        })
        .collect_vec();
    assert_eq!(
        compiled_targets,
        TargetKind::ALL
            .into_iter()
            .map(|target| (
                target,
                vec![format!(".globl {}check_alloc12", target.as_sym())]
            ))
            .collect_vec()
    );

    assert_eq!(
        compile_and_run_extension_on_host("alloc1_alloc2.ssa"),
        "42\n"
    );
}

#[test]
fn ext_quoted_globals_omit_apple_underscore_and_run_on_host() {
    let src = read_extension("quoted_globals.ssa");

    let expected_amd64_apple = concat!(
        ".data\n",
        ".balign 4\n",
        ".globl \"raw.sym\"\n",
        "\"raw.sym\":\n",
        "\t.int 123\n",
        "/* end data */\n\n",
        ".text\n",
        ".balign 16\n",
        ".globl \"raw.fn\"\n",
        "\"raw.fn\":\n",
        "\tendbr64\n",
        "\tmovl \"raw.sym\"(%rip), %eax\n",
        "\tret\n",
        "/* end function \"raw.fn\" */\n\n",
    );
    let expected_arm64_apple = concat!(
        ".data\n",
        ".balign 4\n",
        ".globl \"raw.sym\"\n",
        "\"raw.sym\":\n",
        "\t.int 123\n",
        "/* end data */\n\n",
        ".text\n",
        ".balign 4\n",
        ".globl \"raw.fn\"\n",
        "\"raw.fn\":\n",
        "\thint\t#34\n",
        "\tstp\tx29, x30, [sp, -16]!\n",
        "\tmov\tx29, sp\n",
        "\tadrp\tx0, \"raw.sym\"@page\n",
        "\tadd\tx0, x0, \"raw.sym\"@pageoff\n",
        "\tldr\tw0, [x0]\n",
        "\tldp\tx29, x30, [sp], 16\n",
        "\tret\n",
        "/* end function \"raw.fn\" */\n\n",
    );

    [
        (TargetKind::Amd64Apple, expected_amd64_apple),
        (TargetKind::Arm64Apple, expected_arm64_apple),
    ]
    .into_iter()
    .for_each(|(target, expected_asm)| {
        let asm = compile_to_asm("quoted_globals.ssa", &src, target);
        assert_eq!(
            asm, expected_asm,
            "target {target} must emit quoted globals verbatim without '_' prefix"
        );
    });

    assert_eq!(
        compile_and_run_extension_on_host("quoted_globals.ssa"),
        "123\n"
    );
}

#[test]
fn ext_extern_thread_order_compiles_on_supported_targets() {
    let src = read_extension("extern_thread_order.ssa");

    let cases: [(TargetKind, &[&str], &[&str]); 3] = [
        (
            TargetKind::Amd64Sysv,
            &[
                "\tendbr64",
                "\tmovq %fs:0, %rax",
                "\taddq et_var@gottpoff(%rip), %rax",
                "\tret",
            ],
            &["\tendbr64", "\tmovq ext_var@gotpcrel(%rip), %rax", "\tret"],
        ),
        (
            TargetKind::Amd64Apple,
            &[
                "\tendbr64",
                "\tmovq _et_var@tlvp(%rip), %rdi",
                "\tmovq (%rdi), %rax",
                "\tcallq *%rax",
                "\tret",
            ],
            &["\tendbr64", "\tmovq _ext_var@gotpcrel(%rip), %rax", "\tret"],
        ),
        (
            TargetKind::Arm64Apple,
            &[
                "\thint\t#34",
                "\tstp\tx29, x30, [sp, -16]!",
                "\tmov\tx29, sp",
                "\tadrp\tx0, _et_var@tlvppage",
                "\tldr\tx0, [x0, _et_var@tlvppageoff]",
                "\tldr\tx1, [x0]",
                "\tblr\tx1",
                "\tldp\tx29, x30, [sp], 16",
                "\tret",
            ],
            &[
                "\thint\t#34",
                "\tstp\tx29, x30, [sp, -16]!",
                "\tmov\tx29, sp",
                "\tadrp\tx0, _ext_var@gotpage",
                "\tldr\tx0, [x0, _ext_var@gotpageoff]",
                "\tldp\tx29, x30, [sp], 16",
                "\tret",
            ],
        ),
    ];

    cases
        .into_iter()
        .for_each(|(target, expected_tls, expected_ext)| {
            let asm = compile_to_asm("extern_thread_order.ssa", &src, target);
            let prefix = target.as_sym();
            let globl_lines = asm
                .lines()
                .map(str::trim)
                .filter(|line| line.starts_with(".globl "))
                .collect_vec();
            assert_eq!(
                globl_lines,
                vec![
                    format!(".globl {prefix}addr_ext_thr"),
                    format!(".globl {prefix}addr_thr_ext"),
                    format!(".globl {prefix}addr_ext"),
                ]
            );

            let extract_fn_body = |fn_name: &str| -> Vec<&str> {
                let start_label = format!("{prefix}{fn_name}:");
                let end_marker = format!("/* end function {fn_name} */");
                let mut inside = false;
                asm.lines()
                    .filter(|line| {
                        if *line == start_label {
                            inside = true;
                            false
                        } else if *line == end_marker {
                            inside = false;
                            false
                        } else {
                            inside && !line.starts_with(".type ") && !line.starts_with(".size ")
                        }
                    })
                    .collect_vec()
            };

            let ext_thr_body = extract_fn_body("addr_ext_thr");
            let thr_ext_body = extract_fn_body("addr_thr_ext");
            let ext_body = extract_fn_body("addr_ext");

            assert_eq!(
                ext_thr_body, expected_tls,
                "addr_ext_thr must emit target TLS lowering on {target}"
            );
            assert_eq!(
                thr_ext_body, expected_tls,
                "addr_thr_ext must emit target TLS lowering on {target}"
            );
            assert_eq!(
                ext_body, expected_ext,
                "addr_ext must emit non-TLS GOT lowering on {target}"
            );
            assert_eq!(
                ext_thr_body, thr_ext_body,
                "extern thread and thread extern must lower identically on {target}"
            );
            assert_ne!(
                ext_thr_body, ext_body,
                "extern thread lowering must remain distinct from plain extern on {target}"
            );
        });

    let host = TargetKind::default_for_host();
    if matches!(
        host,
        TargetKind::Amd64Sysv | TargetKind::Amd64Apple | TargetKind::Arm64Apple
    ) {
        assert_eq!(
            compile_and_run_extension_on_host("extern_thread_order.ssa"),
            "1 77 99\n"
        );
    }
}

#[test]
fn ext_multifile_cli_emits_single_fp_pool_and_non_colliding_labels() {
    let mf_a = extensions_dir().join("multifile_a.ssa");
    let mf_b = extensions_dir().join("multifile_b.ssa");

    let output = Command::new(env!("CARGO_BIN_EXE_qbe"))
        .args(["-t", "arm64"])
        .arg(&mf_a)
        .arg(&mf_b)
        .output()
        .expect("run qbe CLI on multifile inputs");

    assert_eq!(output.status.code(), Some(0));
    assert_eq!(String::from_utf8(output.stderr).expect("stderr utf-8"), "");
    let asm = String::from_utf8(output.stdout).expect("stdout utf-8");

    let expected_asm = concat!(
        ".file 1 \"multifile_a.c\"\n",
        ".text\n",
        ".balign 16\n",
        ".globl mf_add_a\n",
        "mf_add_a:\n",
        "\thint\t#34\n",
        "\tstp\tx29, x30, [sp, -16]!\n",
        "\tmov\tx29, sp\n",
        "\t.loc 1 10 1\n",
        "\tcmp\tw0, #0\n",
        "\tbne\t.L2\n",
        "\tadrp\tx0, \".Lfp0\"\n",
        "\tadd\tx0, x0, #:lo12:\".Lfp0\"\n",
        "\tldr\td1, [x0]\n",
        "\tfsub\td0, d0, d1\n",
        "\tb\t.L3\n",
        ".L2:\n",
        "\tadrp\tx0, \".Lfp0\"\n",
        "\tadd\tx0, x0, #:lo12:\".Lfp0\"\n",
        "\tldr\td1, [x0]\n",
        "\tfadd\td0, d0, d1\n",
        ".L3:\n",
        "\tldp\tx29, x30, [sp], 16\n",
        "\tret\n",
        ".type mf_add_a, @function\n",
        ".size mf_add_a, .-mf_add_a\n",
        "/* end function mf_add_a */\n\n",
        ".file 2 \"multifile_b.c\"\n",
        ".text\n",
        ".balign 16\n",
        ".globl mf_add_b\n",
        "mf_add_b:\n",
        "\thint\t#34\n",
        "\tstp\tx29, x30, [sp, -16]!\n",
        "\tmov\tx29, sp\n",
        "\t.loc 2 20 1\n",
        "\tcmp\tw0, #0\n",
        "\tbne\t.L6\n",
        "\tadrp\tx0, \".Lfp1\"\n",
        "\tadd\tx0, x0, #:lo12:\".Lfp1\"\n",
        "\tldr\td1, [x0]\n",
        "\tfsub\td0, d0, d1\n",
        "\tb\t.L7\n",
        ".L6:\n",
        "\tadrp\tx0, \".Lfp1\"\n",
        "\tadd\tx0, x0, #:lo12:\".Lfp1\"\n",
        "\tldr\td1, [x0]\n",
        "\tfadd\td0, d0, d1\n",
        ".L7:\n",
        "\tldp\tx29, x30, [sp], 16\n",
        "\tret\n",
        ".type mf_add_b, @function\n",
        ".size mf_add_b, .-mf_add_b\n",
        "/* end function mf_add_b */\n\n",
        "/* floating point constants */\n",
        ".section .rodata\n",
        ".p2align 3\n",
        ".Lfp0:\n",
        "\t.quad 4609434218613702656 /* 1.500000 */\n\n",
        ".section .rodata\n",
        ".p2align 3\n",
        ".Lfp1:\n",
        "\t.quad 4612811918334230528 /* 2.500000 */\n\n",
        ".section .note.GNU-stack,\"\",@progbits\n",
    );
    assert_eq!(asm, expected_asm);

    let local_labels = asm
        .lines()
        .filter(|line| line.starts_with(".L") && line.ends_with(':'))
        .collect_vec();
    assert_eq!(
        local_labels,
        vec![".L2:", ".L3:", ".L6:", ".L7:", ".Lfp0:", ".Lfp1:"]
    );
    let unique_labels: BTreeSet<&str> = local_labels.iter().copied().collect();
    assert_eq!(unique_labels.len(), local_labels.len());

    assert_eq!(
        compile_and_run_extension_on_host("multifile_a.ssa"),
        "11.5\n"
    );
    assert_eq!(
        compile_and_run_extension_on_host("multifile_b.ssa"),
        "12.5\n"
    );
}

#[test]
fn ext_large_rle_type_compiles_all_targets_within_rss_budget_and_runs() {
    let src = read_extension("large_rle_type.ssa");
    #[cfg(target_os = "linux")]
    let hwm_before_kib = {
        let before = peak_rss_kib().expect("Linux must report process VmHWM");
        assert!(before > 0, "process VmHWM must be non-zero");
        before
    };

    let compiled_globals = TargetKind::ALL
        .into_iter()
        .map(|target| {
            let asm = compile_to_asm("large_rle_type.ssa", &src, target);
            let prefix = target.as_sym();
            let globls = asm
                .lines()
                .map(str::trim)
                .filter(|line| line.starts_with(".globl "))
                .map(str::to_string)
                .collect_vec();
            (
                target,
                globls,
                vec![
                    format!(".globl {prefix}read_first_byte"),
                    format!(".globl {prefix}rle_ok"),
                ],
            )
        })
        .collect_vec();

    let max_budget_kib = 64 * 1024;
    #[cfg(target_os = "linux")]
    {
        let hwm_after_kib = peak_rss_kib().expect("Linux must report process VmHWM");
        let hwm_delta_kib = hwm_after_kib.saturating_sub(hwm_before_kib);
        assert!(
            hwm_delta_kib < max_budget_kib,
            "RLE type exceeded peak RSS budget: delta {hwm_delta_kib} KiB >= {max_budget_kib} KiB (before={hwm_before_kib}, after={hwm_after_kib})"
        );
    }
    #[cfg(not(target_os = "linux"))]
    {
        let fixture = extensions_dir().join("large_rle_type.ssa");
        TargetKind::ALL.into_iter().for_each(|target| {
            let peak_kib = peak_rss_kib(&fixture, target)
                .expect("host `/usr/bin/time -l` must report child maximum resident set size");
            assert!(
                peak_kib > 0 && peak_kib < max_budget_kib,
                "RLE type exceeded peak RSS budget on {target}: peak {peak_kib} KiB (limit < {max_budget_kib} KiB)"
            );
        });
    }

    compiled_globals
        .into_iter()
        .for_each(|(target, actual, expected)| {
            assert_eq!(actual, expected, "unexpected globals on {target}");
        });

    assert_eq!(
        compile_and_run_extension_on_host("large_rle_type.ssa"),
        "42\n"
    );
}

#[test]
fn ext_rv64_lp64d_boundary_aggregates_compile_and_run_on_host() {
    let expected_d1_asm = concat!(
        ".text\n",
        ".balign 16\n",
        ".globl q_d1\n",
        "q_d1:\n",
        "\tsd fp, -16(sp)\n",
        "\tsd ra, -8(sp)\n",
        "\tadd fp, sp, -16\n",
        "\tadd sp, sp, -32\n",
        "\tadd t0, fp, -8\n",
        "\tadd t0, t0, 0\n",
        "\tfsd fa7, 0(t0)\n",
        "\tfld ft0, -8(fp)\n",
        "\tfadd.d fa0, fa0, ft0\n",
        "\tadd sp, fp, 16\n",
        "\tld ra, 8(fp)\n",
        "\tld fp, 0(fp)\n",
        "\tret\n",
        ".type q_d1, @function\n",
        ".size q_d1, .-q_d1\n",
        "/* end function q_d1 */\n\n",
        ".section .note.GNU-stack,\"\",@progbits\n",
    );
    let expected_dd_asm = concat!(
        ".text\n",
        ".balign 16\n",
        ".globl q_dd\n",
        "q_dd:\n",
        "\tsd fp, -16(sp)\n",
        "\tsd ra, -8(sp)\n",
        "\tadd fp, sp, -16\n",
        "\tadd sp, sp, -32\n",
        "\tadd t0, fp, -16\n",
        "\tadd t0, t0, 8\n",
        "\tfsd fa7, 0(t0)\n",
        "\tadd t0, fp, -16\n",
        "\tadd t0, t0, 0\n",
        "\tfsd fa6, 0(t0)\n",
        "\tfld ft0, -16(fp)\n",
        "\tadd t0, fp, -16\n",
        "\tadd t0, t0, 8\n",
        "\tfld ft1, 0(t0)\n",
        "\tfadd.d fa0, ft0, ft1\n",
        "\tadd sp, fp, 16\n",
        "\tld ra, 8(fp)\n",
        "\tld fp, 0(fp)\n",
        "\tret\n",
        ".type q_dd, @function\n",
        ".size q_dd, .-q_dd\n",
        "/* end function q_dd */\n\n",
        ".section .note.GNU-stack,\"\",@progbits\n",
    );
    let expected_fl_asm = concat!(
        ".text\n",
        ".balign 16\n",
        ".globl q_fl\n",
        "q_fl:\n",
        "\tsd fp, -16(sp)\n",
        "\tsd ra, -8(sp)\n",
        "\tadd fp, sp, -16\n",
        "\tadd sp, sp, -32\n",
        "\tadd t0, fp, -16\n",
        "\tadd t0, t0, 8\n",
        "\tsd a7, 0(t0)\n",
        "\tadd t0, fp, -16\n",
        "\tadd t0, t0, 0\n",
        "\tfsw fa7, 0(t0)\n",
        "\tflw ft0, -16(fp)\n",
        "\tfcvt.l.s t0, ft0, rtz\n",
        "\tadd t1, fp, -16\n",
        "\tadd t1, t1, 8\n",
        "\tld t1, 0(t1)\n",
        "\tadd a0, t0, t1\n",
        "\tadd sp, fp, 16\n",
        "\tld ra, 8(fp)\n",
        "\tld fp, 0(fp)\n",
        "\tret\n",
        ".type q_fl, @function\n",
        ".size q_fl, .-q_fl\n",
        "/* end function q_fl */\n\n",
        ".section .note.GNU-stack,\"\",@progbits\n",
    );

    let cases = [
        ("rv64_lp64d_d1_8th.ssa", expected_d1_asm, "50.0\n"),
        ("rv64_lp64d_dd_7th8th.ssa", expected_dd_asm, "37.0\n"),
        ("rv64_lp64d_fl_8th.ssa", expected_fl_asm, "126\n"),
    ];

    cases
        .into_iter()
        .for_each(|(name, expected_asm, expected_out)| {
            let src = read_extension(name);
            let rv64_asm = compile_to_asm(name, &src, TargetKind::Rv64);
            assert_eq!(rv64_asm, expected_asm);
            assert_eq!(compile_and_run_extension_on_host(name), expected_out);
        });
}

#[test]
fn ext_inventory_matches_all_tested_extension_fixtures() {
    let actual_files = fs::read_dir(extensions_dir())
        .expect("extensions dir readable")
        .map(|entry| {
            entry
                .expect("dir entry readable")
                .file_name()
                .into_string()
                .expect("filename utf-8")
        })
        .sorted()
        .collect_vec();

    let covered_files = vec![
        "alloc1_alloc2.ssa".to_string(),
        "common_data.ssa".to_string(),
        "dbg_file_loc.ssa".to_string(),
        "extern_thread_order.ssa".to_string(),
        "large_rle_type.ssa".to_string(),
        "multifile_a.ssa".to_string(),
        "multifile_b.ssa".to_string(),
        "quoted_globals.ssa".to_string(),
        "rv64_lp64d_d1_8th.ssa".to_string(),
        "rv64_lp64d_dd_7th8th.ssa".to_string(),
        "rv64_lp64d_fl_8th.ssa".to_string(),
    ];

    assert_eq!(actual_files, covered_files);
}
