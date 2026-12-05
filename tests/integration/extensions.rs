#[path = "common.rs"]
mod common;

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use itertools::Itertools;
use qbe_driver::{CompileOptions, TargetKind, compile_source};
use tempfile::tempdir;

const ELF_MAGIC: [u8; 4] = [0x7f, b'E', b'L', b'F'];
const ELFCLASS64: u8 = 2;
const ELFDATA2LSB: u8 = 1;
const ET_REL: u16 = 1;
const EM_X86_64: u16 = 0x003e;
const EM_AARCH64: u16 = 0x00b7;
const EM_RISCV: u16 = 0x00f3;

const MH_MAGIC_64: u32 = 0xfeed_facf;
const CPU_TYPE_X86_64: u32 = 0x0100_0007;
const CPU_TYPE_ARM64: u32 = 0x0100_000c;
const MH_OBJECT: u32 = 1;

const IMAGE_FILE_MACHINE_AMD64: u16 = 0x8664;

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum ExpectedObjFormat {
    Elf64 { e_machine: u16 },
    MachO64 { cpu_type: u32 },
    PeCoffAmd64,
}

fn clang_bin() -> String {
    std::env::var("QBE_CLANG").unwrap_or_else(|_| "clang".to_string())
}

fn target_clang_spec(target: TargetKind) -> (&'static str, ExpectedObjFormat) {
    match target {
        TargetKind::Amd64Sysv => (
            "x86_64-unknown-linux-gnu",
            ExpectedObjFormat::Elf64 {
                e_machine: EM_X86_64,
            },
        ),
        TargetKind::Amd64Apple => (
            "x86_64-apple-darwin",
            ExpectedObjFormat::MachO64 {
                cpu_type: CPU_TYPE_X86_64,
            },
        ),
        TargetKind::Amd64Win => ("x86_64-pc-windows-gnu", ExpectedObjFormat::PeCoffAmd64),
        TargetKind::Arm64 => (
            "aarch64-unknown-linux-gnu",
            ExpectedObjFormat::Elf64 {
                e_machine: EM_AARCH64,
            },
        ),
        TargetKind::Arm64Apple => (
            "aarch64-apple-darwin",
            ExpectedObjFormat::MachO64 {
                cpu_type: CPU_TYPE_ARM64,
            },
        ),
        TargetKind::Rv64 => (
            "riscv64-unknown-linux-gnu",
            ExpectedObjFormat::Elf64 {
                e_machine: EM_RISCV,
            },
        ),
    }
}

fn verify_object_header(label: &str, bytes: &[u8], format: ExpectedObjFormat) {
    match format {
        ExpectedObjFormat::Elf64 { e_machine } => {
            assert!(
                bytes.len() >= 64,
                "{label}: ELF64 object too small ({} bytes < 64)",
                bytes.len()
            );
            assert_eq!(bytes[0..4], ELF_MAGIC, "{label}: invalid ELF magic");
            assert_eq!(bytes[4], ELFCLASS64, "{label}: expected ELFCLASS64");
            assert_eq!(bytes[5], ELFDATA2LSB, "{label}: expected ELFDATA2LSB");
            let e_type = u16::from_le_bytes([bytes[16], bytes[17]]);
            assert_eq!(e_type, ET_REL, "{label}: expected ET_REL object");
            let actual_machine = u16::from_le_bytes([bytes[18], bytes[19]]);
            assert_eq!(
                actual_machine, e_machine,
                "{label}: unexpected ELF e_machine"
            );
            let e_shnum = u16::from_le_bytes([bytes[60], bytes[61]]);
            assert!(e_shnum > 0, "{label}: ELF64 object has 0 sections");
        }
        ExpectedObjFormat::MachO64 { cpu_type } => {
            assert!(
                bytes.len() >= 32,
                "{label}: Mach-O object too small ({} bytes < 32)",
                bytes.len()
            );
            let magic = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
            assert_eq!(magic, MH_MAGIC_64, "{label}: invalid Mach-O 64 magic");
            let actual_cpu = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]);
            assert_eq!(actual_cpu, cpu_type, "{label}: unexpected Mach-O cputype");
            let filetype = u32::from_le_bytes([bytes[12], bytes[13], bytes[14], bytes[15]]);
            assert_eq!(filetype, MH_OBJECT, "{label}: expected MH_OBJECT");
            let ncmds = u32::from_le_bytes([bytes[16], bytes[17], bytes[18], bytes[19]]);
            assert!(ncmds > 0, "{label}: Mach-O object has 0 load commands");
        }
        ExpectedObjFormat::PeCoffAmd64 => {
            assert!(
                bytes.len() >= 20,
                "{label}: PE/COFF object too small ({} bytes < 20)",
                bytes.len()
            );
            let machine = u16::from_le_bytes([bytes[0], bytes[1]]);
            assert_eq!(
                machine, IMAGE_FILE_MACHINE_AMD64,
                "{label}: unexpected PE/COFF machine"
            );
            let num_sections = u16::from_le_bytes([bytes[2], bytes[3]]);
            assert!(num_sections > 0, "{label}: PE/COFF object has 0 sections");
            let opt_hdr_size = u16::from_le_bytes([bytes[16], bytes[17]]);
            assert_eq!(
                opt_hdr_size, 0,
                "{label}: expected PE/COFF SizeOfOptionalHeader 0"
            );
        }
    }
}

fn assemble_for_target(work_dir: &Path, clang: &str, name: &str, target: TargetKind, asm: &str) {
    let (triple, format) = target_clang_spec(target);
    let stem = name.strip_suffix(".ssa").unwrap_or(name);
    let label = format!("{name} ({target})");
    let s_path = work_dir.join(format!("{stem}_{}.s", target.name()));
    let o_path = work_dir.join(format!("{stem}_{}.o", target.name()));

    fs::write(&s_path, asm).unwrap_or_else(|err| {
        panic!(
            "{label}: failed to write assembly {}: {err}",
            s_path.display()
        )
    });

    let output = Command::new(clang)
        .args(["-target", triple, "-c", "-x", "assembler"])
        .arg(&s_path)
        .arg("-o")
        .arg(&o_path)
        .output()
        .unwrap_or_else(|err| panic!("{label}: failed to spawn '{clang}': {err}"));

    let stdout = String::from_utf8(output.stdout)
        .unwrap_or_else(|err| panic!("{label}: clang stdout not UTF-8: {err}"));
    let stderr = String::from_utf8(output.stderr)
        .unwrap_or_else(|err| panic!("{label}: clang stderr not UTF-8: {err}"));

    assert_eq!(
        output.status.code(),
        Some(0),
        "{label}: clang ({triple}) failed:\nstderr:\n{stderr}\nstdout:\n{stdout}"
    );
    assert_eq!(
        stderr, "",
        "{label}: unexpected clang stderr on {triple}:\n{stderr}"
    );
    assert_eq!(
        stdout, "",
        "{label}: unexpected clang stdout on {triple}:\n{stdout}"
    );

    let obj_bytes = fs::read(&o_path)
        .unwrap_or_else(|err| panic!("{label}: failed to read object {}: {err}", o_path.display()));
    verify_object_header(&label, &obj_bytes, format);
}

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
    assert_eq!(
        run_out.status.code(),
        Some(0),
        "{name}: extension driver must exit 0"
    );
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

    let expected_asm = concat!(
        ".file 1 \"dbg_file_loc.c\"\n",
        ".text\n",
        ".balign 16\n",
        ".globl dbg_add\n",
        "dbg_add:\n",
        "\thint\t#34\n",
        "\tstp\tx29, x30, [sp, -16]!\n",
        "\tmov\tx29, sp\n",
        "\t.loc 1 10 4\n",
        "\tadd\tw0, w0, w1\n",
        "\t.loc 1 11\n",
        "\tldp\tx29, x30, [sp], 16\n",
        "\tret\n",
        ".type dbg_add, @function\n",
        ".size dbg_add, .-dbg_add\n",
        "/* end function dbg_add */\n\n",
        ".section .note.GNU-stack,\"\",@progbits\n",
    );
    assert_eq!(asm, expected_asm);

    assert_eq!(
        compile_and_run_extension_on_host("dbg_file_loc.ssa"),
        "42\n"
    );
}

#[test]
fn ext_common_data_emits_comm_and_runs() {
    let src = read_extension("common_data.ssa");
    let asm_arm64 = compile_to_asm("common_data.ssa", &src, TargetKind::Arm64);
    let expected_arm64 = concat!(
        ".comm comm_buf,16,8\n",
        "/* end data */\n\n",
        ".bss\n",
        ".balign 8\n",
        "empty_dat:\n",
        "\t.fill 0,1,0\n",
        "/* end data */\n\n",
        ".text\n",
        ".balign 16\n",
        ".globl comm_ptr\n",
        "comm_ptr:\n",
        "\thint\t#34\n",
        "\tstp\tx29, x30, [sp, -16]!\n",
        "\tmov\tx29, sp\n",
        "\tadrp\tx0, comm_buf\n",
        "\tadd\tx0, x0, #:lo12:comm_buf\n",
        "\tldp\tx29, x30, [sp], 16\n",
        "\tret\n",
        ".type comm_ptr, @function\n",
        ".size comm_ptr, .-comm_ptr\n",
        "/* end function comm_ptr */\n\n",
        ".text\n",
        ".balign 16\n",
        ".globl empty_ptr\n",
        "empty_ptr:\n",
        "\thint\t#34\n",
        "\tstp\tx29, x30, [sp, -16]!\n",
        "\tmov\tx29, sp\n",
        "\tadrp\tx0, empty_dat\n",
        "\tadd\tx0, x0, #:lo12:empty_dat\n",
        "\tldp\tx29, x30, [sp], 16\n",
        "\tret\n",
        ".type empty_ptr, @function\n",
        ".size empty_ptr, .-empty_ptr\n",
        "/* end function empty_ptr */\n\n",
        ".section .note.GNU-stack,\"\",@progbits\n",
    );
    assert_eq!(asm_arm64, expected_arm64);

    let asm_apple = compile_to_asm("common_data.ssa", &src, TargetKind::Arm64Apple);
    let expected_apple = concat!(
        ".comm _comm_buf,16,8\n",
        "/* end data */\n\n",
        ".bss\n",
        ".balign 8\n",
        "_empty_dat:\n",
        "\t.fill 0,1,0\n",
        "/* end data */\n\n",
        ".text\n",
        ".balign 4\n",
        ".globl _comm_ptr\n",
        "_comm_ptr:\n",
        "\thint\t#34\n",
        "\tstp\tx29, x30, [sp, -16]!\n",
        "\tmov\tx29, sp\n",
        "\tadrp\tx0, _comm_buf@page\n",
        "\tadd\tx0, x0, _comm_buf@pageoff\n",
        "\tldp\tx29, x30, [sp], 16\n",
        "\tret\n",
        "/* end function comm_ptr */\n\n",
        ".text\n",
        ".balign 4\n",
        ".globl _empty_ptr\n",
        "_empty_ptr:\n",
        "\thint\t#34\n",
        "\tstp\tx29, x30, [sp, -16]!\n",
        "\tmov\tx29, sp\n",
        "\tadrp\tx0, _empty_dat@page\n",
        "\tadd\tx0, x0, _empty_dat@pageoff\n",
        "\tldp\tx29, x30, [sp], 16\n",
        "\tret\n",
        "/* end function empty_ptr */\n\n",
    );
    assert_eq!(asm_apple, expected_apple);

    assert_eq!(compile_and_run_extension_on_host("common_data.ssa"), "0\n");
}

#[test]
fn ext_alloc1_alloc2_compiles_all_targets_and_runs_on_host() {
    let src = read_extension("alloc1_alloc2.ssa");
    let clang = clang_bin();
    let work = tempdir().expect("create tempdir for alloc1_alloc2 assembly");
    let compiled_targets = TargetKind::ALL
        .into_iter()
        .map(|target| {
            let asm = compile_to_asm("alloc1_alloc2.ssa", &src, target);
            assemble_for_target(work.path(), &clang, "alloc1_alloc2.ssa", target, &asm);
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

    let compiled_targets = TargetKind::ALL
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
                asm,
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
            hwm_after_kib < max_budget_kib,
            "RLE type exceeded total process VmHWM budget: {hwm_after_kib} KiB >= {max_budget_kib} KiB (before={hwm_before_kib})"
        );
        assert!(
            hwm_delta_kib < max_budget_kib,
            "RLE type exceeded peak RSS delta budget: delta {hwm_delta_kib} KiB >= {max_budget_kib} KiB (before={hwm_before_kib}, after={hwm_after_kib})"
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

    let clang = clang_bin();
    let work = tempdir().expect("create tempdir for large_rle_type assembly");
    compiled_targets
        .into_iter()
        .for_each(|(target, asm, actual, expected)| {
            assert_eq!(actual, expected, "unexpected globals on {target}");
            assemble_for_target(work.path(), &clang, "large_rle_type.ssa", target, &asm);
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
