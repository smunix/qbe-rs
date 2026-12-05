#[path = "common.rs"]
mod common;

use std::collections::BTreeSet;
use std::fs;
use std::io::{self, Write};
use std::path::Path;
use std::process::Command;
use std::sync::{Arc, Mutex};
use std::thread;

use itertools::Itertools;
use qbe_driver::{CompileOptions, DebugFlags, TargetKind, compile_source};
use tempfile::tempdir;

const MH_MAGIC_64: u32 = 0xfeed_facf;
const CPU_TYPE_X86_64: u32 = 0x0100_0007;
const CPU_TYPE_ARM64: u32 = 0x0100_000c;
const MH_OBJECT: u32 = 1;
const IMAGE_FILE_MACHINE_AMD64: u16 = 0x8664;

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum ExpectedObjFormat {
    MachO64 { cpu_type: u32 },
    PeCoffAmd64,
}

#[derive(Clone, Default)]
struct SharedBuf(Arc<Mutex<Vec<u8>>>);

impl SharedBuf {
    fn snapshot(&self) -> String {
        let guard = self.0.lock().expect("lock shared debug buffer");
        String::from_utf8(guard.clone()).expect("debug output must be valid UTF-8")
    }
}

impl Write for SharedBuf {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        let mut guard = self.0.lock().expect("lock shared debug buffer");
        guard.extend_from_slice(buf);
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn clang_bin() -> String {
    std::env::var("QBE_CLANG").unwrap_or_else(|_| "clang".to_string())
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

fn verify_object_header(name: &str, bytes: &[u8], format: ExpectedObjFormat) -> Result<(), String> {
    match format {
        ExpectedObjFormat::MachO64 { cpu_type } => {
            if bytes.len() < 32 {
                return Err(format!(
                    "{name}: Mach-O object too small ({} bytes < 32)",
                    bytes.len()
                ));
            }
            let magic = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
            if magic != MH_MAGIC_64 {
                return Err(format!(
                    "{name}: expected Mach-O 64 magic {MH_MAGIC_64:#010x}, got {magic:#010x}"
                ));
            }
            let actual_cpu = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]);
            if actual_cpu != cpu_type {
                return Err(format!(
                    "{name}: expected Mach-O cputype {cpu_type:#010x}, got {actual_cpu:#010x}"
                ));
            }
            let filetype = u32::from_le_bytes([bytes[12], bytes[13], bytes[14], bytes[15]]);
            if filetype != MH_OBJECT {
                return Err(format!(
                    "{name}: expected Mach-O MH_OBJECT ({MH_OBJECT}), got {filetype}"
                ));
            }
            let ncmds = u32::from_le_bytes([bytes[16], bytes[17], bytes[18], bytes[19]]);
            if ncmds == 0 {
                return Err(format!("{name}: Mach-O object has 0 load commands"));
            }
            Ok(())
        }
        ExpectedObjFormat::PeCoffAmd64 => {
            if bytes.len() < 20 {
                return Err(format!(
                    "{name}: PE/COFF object too small ({} bytes < 20)",
                    bytes.len()
                ));
            }
            let machine = u16::from_le_bytes([bytes[0], bytes[1]]);
            if machine != IMAGE_FILE_MACHINE_AMD64 {
                return Err(format!(
                    "{name}: expected PE/COFF AMD64 machine {IMAGE_FILE_MACHINE_AMD64:#06x}, got {machine:#06x}"
                ));
            }
            let num_sections = u16::from_le_bytes([bytes[2], bytes[3]]);
            if num_sections == 0 {
                return Err(format!("{name}: PE/COFF object has 0 sections"));
            }
            let opt_hdr_size = u16::from_le_bytes([bytes[16], bytes[17]]);
            if opt_hdr_size != 0 {
                return Err(format!(
                    "{name}: expected PE/COFF object SizeOfOptionalHeader 0, got {opt_hdr_size}"
                ));
            }
            Ok(())
        }
    }
}

fn assemble_asm_with_clang(
    work_dir: &Path,
    clang: &str,
    triple: &str,
    format: ExpectedObjFormat,
    stem: &str,
    name: &str,
    asm: &str,
) -> Result<(), String> {
    let s_path = work_dir.join(format!("{stem}.s"));
    let o_path = work_dir.join(format!("{stem}.o"));
    if o_path.exists() {
        return Err(format!(
            "{name}: stale object file already existed at {}",
            o_path.display()
        ));
    }

    fs::write(&s_path, asm).map_err(|err| format!("{name}: write .s failed: {err}"))?;
    let s_mtime = fs::metadata(&s_path)
        .and_then(|m| m.modified())
        .map_err(|err| format!("{name}: stat .s mtime failed: {err}"))?;

    let output = Command::new(clang)
        .args(["-target", triple, "-c", "-x", "assembler"])
        .arg(&s_path)
        .arg("-o")
        .arg(&o_path)
        .output()
        .map_err(|err| format!("{name}: failed to spawn '{clang}': {err}"))?;

    let stdout = String::from_utf8(output.stdout)
        .map_err(|err| format!("{name}: clang stdout not UTF-8: {err}"))?;
    let stderr = String::from_utf8(output.stderr)
        .map_err(|err| format!("{name}: clang stderr not UTF-8: {err}"))?;

    if output.status.code() != Some(0) {
        return Err(format!(
            "{name}: clang ({triple}) exited {:?}:\nstderr:\n{stderr}\nstdout:\n{stdout}",
            output.status.code()
        ));
    }
    if !stderr.is_empty() {
        return Err(format!("{name}: unexpected clang warnings:\n{stderr}"));
    }
    if !stdout.is_empty() {
        return Err(format!("{name}: unexpected clang stdout:\n{stdout}"));
    }

    let o_meta =
        fs::metadata(&o_path).map_err(|err| format!("{name}: missing assembled .o file: {err}"))?;
    let o_mtime = o_meta
        .modified()
        .map_err(|err| format!("{name}: stat .o mtime failed: {err}"))?;
    if o_mtime < s_mtime {
        return Err(format!(
            "{name}: assembled .o mtime ({o_mtime:?}) older than .s mtime ({s_mtime:?})"
        ));
    }

    let obj_bytes = fs::read(&o_path).map_err(|err| format!("{name}: read .o failed: {err}"))?;
    verify_object_header(name, &obj_bytes, format)
}

fn compile_and_assemble_fixture(
    work_dir: &Path,
    clang: &str,
    triple: &str,
    format: ExpectedObjFormat,
    target: TargetKind,
    name: &str,
    src: &str,
) -> Result<(String, String), String> {
    let mut asm_bytes = Vec::new();
    compile_source(src, name, target, CompileOptions::default(), &mut asm_bytes)
        .map_err(|err| format!("{name}: compile failed: {err}"))?;
    let asm = String::from_utf8(asm_bytes)
        .map_err(|err| format!("{name}: emitted assembly not UTF-8: {err}"))?;

    let stem = name.strip_suffix(".ssa").unwrap_or(name);
    assemble_asm_with_clang(work_dir, clang, triple, format, stem, name, &asm)?;
    Ok((name.to_string(), asm))
}

fn compile_and_assemble_corpus(
    work_dir: &Path,
    clang: &str,
    triple: &str,
    format: ExpectedObjFormat,
    target: TargetKind,
    fixtures: &[(String, String)],
) -> Result<Vec<(String, String)>, Vec<String>> {
    if fixtures.is_empty() {
        return Ok(Vec::new());
    }
    let workers = thread::available_parallelism()
        .map(usize::from)
        .unwrap_or(4)
        .clamp(1, fixtures.len());
    let chunk_size = fixtures.len().div_ceil(workers);

    let results: Vec<Result<(String, String), String>> = thread::scope(|scope| {
        let handles = fixtures
            .chunks(chunk_size)
            .map(|chunk| {
                scope.spawn(move || {
                    chunk
                        .iter()
                        .map(|(name, src)| {
                            compile_and_assemble_fixture(
                                work_dir, clang, triple, format, target, name, src,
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
    });

    let (ok_list, err_list): (Vec<_>, Vec<_>) = results.into_iter().partition_result();
    if err_list.is_empty() {
        Ok(ok_list)
    } else {
        Err(err_list)
    }
}

/// Removes closed `/* ... */` block comments and truncates unclosed `/*` or `//` suffixes.
fn strip_line_comments(line: &str) -> String {
    let mut rem = line;
    std::iter::from_fn(move || {
        if rem.is_empty() {
            return None;
        }
        let next_line = rem.find("//");
        let next_block = rem.find("/*");
        match (next_line, next_block) {
            (Some(l), Some(b)) if l < b => {
                let head = &rem[..l];
                rem = "";
                Some(head)
            }
            (Some(l), None) => {
                let head = &rem[..l];
                rem = "";
                Some(head)
            }
            (_, Some(b)) => {
                let head = &rem[..b];
                let after_open = &rem[b + 2..];
                rem = after_open
                    .find("*/")
                    .map_or("", |close| &after_open[close + 2..]);
                Some(head)
            }
            (None, None) => {
                let head = rem;
                rem = "";
                Some(head)
            }
        }
    })
    .join(" ")
}

/// Detects standalone register operand tokens without false-matching labels or symbol names.
fn find_register_token_uses(asm: &str, forbidden_regs: &[&str]) -> Vec<(usize, String)> {
    asm.lines()
        .enumerate()
        .filter_map(|(idx, raw_line)| {
            let stripped = strip_line_comments(raw_line);
            let hits_forbidden = stripped.split(';').any(|stmt| {
                let trimmed = stmt.trim();
                if trimmed.is_empty() || trimmed.starts_with('.') || trimmed.ends_with(':') {
                    return false;
                }
                trimmed
                    .split(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '.' && c != '%')
                    .any(|tok| {
                        forbidden_regs
                            .iter()
                            .any(|reg| tok.eq_ignore_ascii_case(reg))
                    })
            });
            hits_forbidden.then(|| (idx + 1, raw_line.to_string()))
        })
        .collect_vec()
}

/// Splits emitted assembly into per-function line slices delimited by `/* end function ... */`.
fn split_emitted_functions(asm: &str) -> Vec<(String, Vec<&str>)> {
    let lines = asm.lines().collect_vec();
    let end_indices = lines
        .iter()
        .enumerate()
        .filter_map(|(idx, line)| {
            line.strip_prefix("/* end function ")
                .and_then(|rest| rest.strip_suffix(" */"))
                .map(|fn_name| (idx, fn_name.to_string()))
        })
        .collect_vec();

    end_indices
        .into_iter()
        .map(|(end_idx, fn_name)| {
            let start_idx = lines[..end_idx]
                .iter()
                .rposition(|line| line.trim() == ".text" || line.starts_with(".section "))
                .unwrap_or(0);
            (fn_name, lines[start_idx..=end_idx].to_vec())
        })
        .collect_vec()
}

fn parse_rsp_sub_imm(line: &str) -> Option<i64> {
    let trimmed = line.trim();
    let rest = trimmed.strip_prefix("subq $")?;
    let imm = rest.strip_suffix(", %rsp")?;
    imm.parse::<i64>().ok()
}

fn has_negative_rbp_ref(line: &str) -> bool {
    line.match_indices("(%rbp").any(|(pos, _)| {
        let before = &line[..pos];
        let stripped = before.trim_end_matches(|c: char| c.is_ascii_digit());
        stripped.len() < before.len() && stripped.ends_with('-')
    })
}

#[test]
fn amd64_apple_59_of_59_clang_and_abi() {
    let clang = clang_bin();
    let work = tempdir().expect("create tempdir for amd64_apple assembly");
    let fixtures = collect_active_fixtures();

    let (skipped, active): (Vec<_>, Vec<_>) = fixtures
        .into_iter()
        .partition(|(_, src)| common::is_skipped(src, TargetKind::Amd64Apple.name()));
    let skipped_names = skipped.into_iter().map(|(name, _)| name).collect_vec();
    assert_eq!((active.len(), skipped_names), (59, Vec::<String>::new()));

    let compiled = compile_and_assemble_corpus(
        work.path(),
        &clang,
        "x86_64-apple-darwin",
        ExpectedObjFormat::MachO64 {
            cpu_type: CPU_TYPE_X86_64,
        },
        TargetKind::Amd64Apple,
        &active,
    )
    .unwrap_or_else(|errs| panic!("amd64_apple failures:\n{}", errs.join("\n")));
    assert_eq!(compiled.len(), 59);

    let bad_globls = compiled
        .iter()
        .flat_map(|(name, asm)| {
            asm.lines()
                .map(str::trim)
                .filter_map(move |line| {
                    let sym = line.strip_prefix(".globl ")?;
                    (!sym.starts_with('_')).then(|| format!("{name}: {line}"))
                })
                .collect_vec()
        })
        .collect_vec();
    assert_eq!(bad_globls, Vec::<String>::new());

    let missing_globls = compiled
        .iter()
        .filter(|(_, asm)| !asm.lines().any(|line| line.starts_with(".globl _")))
        .map(|(name, _)| name.clone())
        .collect_vec();
    assert_eq!(missing_globls, Vec::<String>::new());

    let elf_local_labels = compiled
        .iter()
        .flat_map(|(name, asm)| {
            asm.lines()
                .filter(|line| {
                    let code = strip_line_comments(line);
                    code.trim_start().starts_with(".L")
                        || code.contains(".Lbb")
                        || code.contains(".Lfp")
                })
                .map(move |line| format!("{name}: {line}"))
                .collect_vec()
        })
        .collect_vec();
    assert_eq!(elf_local_labels, Vec::<String>::new());

    let has_macho_local_labels = compiled.iter().any(|(_, asm)| {
        asm.lines()
            .any(|line| line.starts_with("Lbb") && line.ends_with(':'))
    });
    assert!(
        has_macho_local_labels,
        "amd64_apple corpus must emit Mach-O Lbb local labels"
    );

    let forbidden_elf_sections = compiled
        .iter()
        .flat_map(|(name, asm)| {
            asm.lines()
                .filter(|line| line.contains(".rodata") || line.contains(".note.GNU-stack"))
                .map(move |line| format!("{name}: {line}"))
                .collect_vec()
        })
        .collect_vec();
    assert_eq!(forbidden_elf_sections, Vec::<String>::new());

    let observed_literal_sections: BTreeSet<&str> = compiled
        .iter()
        .flat_map(|(_, asm)| {
            asm.lines()
                .map(str::trim)
                .filter(|line| line.starts_with(".section __TEXT,__literal"))
        })
        .collect();
    assert_eq!(
        observed_literal_sections,
        BTreeSet::from([
            ".section __TEXT,__literal4,4byte_literals",
            ".section __TEXT,__literal8,8byte_literals",
        ])
    );

    // Corpus fixtures lack FP `neg` instructions, so assemble a dedicated negation unit to cover `__literal16`.
    let literal16_src = concat!(
        "export function d $neg_d(d %x) {\n",
        "@start\n",
        "\t%r =d neg %x\n",
        "\tret %r\n",
        "}\n",
    );
    let (_, literal16_asm) = compile_and_assemble_fixture(
        work.path(),
        &clang,
        "x86_64-apple-darwin",
        ExpectedObjFormat::MachO64 {
            cpu_type: CPU_TYPE_X86_64,
        },
        TargetKind::Amd64Apple,
        "literal16_neg.ssa",
        literal16_src,
    )
    .expect("amd64_apple FP neg must compile and assemble");
    assert_eq!(
        literal16_asm,
        concat!(
            ".text\n",
            ".balign 16\n",
            ".globl _neg_d\n",
            "_neg_d:\n",
            "\tendbr64\n",
            "\txorpd Lfp0(%rip), %xmm0\n",
            "\tret\n",
            "/* end function neg_d */\n\n",
            "/* floating point constants */\n",
            ".section __TEXT,__literal16,16byte_literals\n",
            ".p2align 4\n",
            "Lfp0:\n",
            "\t.quad -9223372036854775808\n",
            "\t.quad 0\n\n",
        )
    );

    let tls_asm = compiled
        .iter()
        .find_map(|(name, asm)| (name == "tls.ssa").then_some(asm.as_str()))
        .expect("tls.ssa must be compiled for amd64_apple");
    let tls_thread_vars_lines = tls_asm
        .lines()
        .filter(|line| {
            *line == ".section __DATA,__thread_vars,thread_local_variables"
                || *line == "\t.quad __tlv_bootstrap"
                || *line == "\t.quad _i$tlv$init"
                || *line == "\t.quad _x$tlv$init"
                || *line == ".section __DATA,__thread_data,thread_local_regular"
        })
        .collect_vec();
    assert_eq!(
        tls_thread_vars_lines,
        vec![
            ".section __DATA,__thread_vars,thread_local_variables",
            "\t.quad __tlv_bootstrap",
            "\t.quad _i$tlv$init",
            ".section __DATA,__thread_data,thread_local_regular",
            ".section __DATA,__thread_vars,thread_local_variables",
            "\t.quad __tlv_bootstrap",
            "\t.quad _x$tlv$init",
            ".section __DATA,__thread_data,thread_local_regular",
        ]
    );
    let tls_tlvp_loads = tls_asm
        .lines()
        .filter(|line| line.contains("@tlvp(%rip)"))
        .collect_vec();
    assert_eq!(
        tls_tlvp_loads,
        vec![
            "\tmovq _i@tlvp(%rip), %rdi",
            "\tmovq _i@tlvp(%rip), %rdi",
            "\tmovq _i@tlvp(%rip), %rdi",
            "\tmovq _x@tlvp(%rip), %rdi",
            "\tmovq _x@tlvp(%rip), %rdi",
            "\tmovq _x@tlvp(%rip), %rdi",
            "\tmovq _x@tlvp(%rip), %rdi",
        ]
    );

    let plt_hits = compiled
        .iter()
        .flat_map(|(name, asm)| {
            asm.lines()
                .filter(|line| line.contains("@plt"))
                .map(move |line| format!("{name}: {line}"))
                .collect_vec()
        })
        .collect_vec();
    assert_eq!(plt_hits, Vec::<String>::new());

    // Corpus fixtures omit `extern` calls, so compile and assemble an explicit extern call to verify zero `@plt`.
    let extern_call_src = concat!(
        "export function w $call_ext() {\n",
        "@start\n",
        "\t%r =w call extern $ext_fn()\n",
        "\tret %r\n",
        "}\n",
    );
    let (_, extern_asm) = compile_and_assemble_fixture(
        work.path(),
        &clang,
        "x86_64-apple-darwin",
        ExpectedObjFormat::MachO64 {
            cpu_type: CPU_TYPE_X86_64,
        },
        TargetKind::Amd64Apple,
        "extern_call.ssa",
        extern_call_src,
    )
    .expect("amd64_apple extern call must compile and assemble");
    assert_eq!(
        extern_asm,
        concat!(
            ".text\n",
            ".balign 16\n",
            ".globl _call_ext\n",
            "_call_ext:\n",
            "\tendbr64\n",
            "\tpushq %rbp\n",
            "\tmovq %rsp, %rbp\n",
            "\tcallq _ext_fn\n",
            "\tleave\n",
            "\tret\n",
            "/* end function call_ext */\n\n",
        )
    );
}

#[test]
fn arm64_apple_58_of_58_clang_and_abi() {
    let clang = clang_bin();
    let work = tempdir().expect("create tempdir for arm64_apple assembly");
    let fixtures = collect_active_fixtures();

    let (skipped, active): (Vec<_>, Vec<_>) = fixtures
        .into_iter()
        .partition(|(_, src)| common::is_skipped(src, TargetKind::Arm64Apple.name()));
    let skipped_names = skipped.into_iter().map(|(name, _)| name).collect_vec();
    assert_eq!(
        (active.len(), skipped_names),
        (58, vec!["dark.ssa".to_string()])
    );

    let compiled = compile_and_assemble_corpus(
        work.path(),
        &clang,
        "aarch64-apple-darwin",
        ExpectedObjFormat::MachO64 {
            cpu_type: CPU_TYPE_ARM64,
        },
        TargetKind::Arm64Apple,
        &active,
    )
    .unwrap_or_else(|errs| panic!("arm64_apple failures:\n{}", errs.join("\n")));
    assert_eq!(compiled.len(), 58);

    let bad_globls = compiled
        .iter()
        .flat_map(|(name, asm)| {
            asm.lines()
                .map(str::trim)
                .filter_map(move |line| {
                    let sym = line.strip_prefix(".globl ")?;
                    (!sym.starts_with('_')).then(|| format!("{name}: {line}"))
                })
                .collect_vec()
        })
        .collect_vec();
    assert_eq!(bad_globls, Vec::<String>::new());

    let missing_globls = compiled
        .iter()
        .filter(|(_, asm)| !asm.lines().any(|line| line.starts_with(".globl _")))
        .map(|(name, _)| name.clone())
        .collect_vec();
    assert_eq!(missing_globls, Vec::<String>::new());

    let elf_local_labels = compiled
        .iter()
        .flat_map(|(name, asm)| {
            asm.lines()
                .filter(|line| {
                    let code = strip_line_comments(line);
                    code.trim_start().starts_with(".L") || code.contains("\".Lfp")
                })
                .map(move |line| format!("{name}: {line}"))
                .collect_vec()
        })
        .collect_vec();
    assert_eq!(elf_local_labels, Vec::<String>::new());

    let has_macho_local_labels = compiled.iter().any(|(_, asm)| {
        asm.lines().any(|line| {
            line.strip_prefix('L')
                .and_then(|rest| rest.strip_suffix(':'))
                .is_some_and(|digits| {
                    !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
                })
        })
    });
    assert!(
        has_macho_local_labels,
        "arm64_apple corpus must emit Mach-O L<digits>: local labels"
    );

    let bad_text_aligns = compiled
        .iter()
        .flat_map(|(name, asm)| {
            let fns = split_emitted_functions(asm);
            assert!(
                !fns.is_empty(),
                "{name}: split_emitted_functions must find at least one function"
            );
            fns.into_iter()
                .filter_map(move |(fn_name, fn_lines)| {
                    let text_pos = fn_lines.iter().position(|line| line.trim() == ".text");
                    let next_line = text_pos.and_then(|pos| fn_lines.get(pos + 1)).copied();
                    (next_line != Some(".balign 4")).then(|| {
                        format!(
                            "{name}::{fn_name}: expected '.balign 4' after '.text', got {next_line:?}"
                        )
                    })
                })
                .collect_vec()
        })
        .collect_vec();
    assert_eq!(bad_text_aligns, Vec::<String>::new());

    let has_page = compiled.iter().any(|(_, asm)| {
        asm.lines()
            .any(|line| line.contains("@page") && !line.contains("@pageoff"))
    });
    let has_pageoff = compiled
        .iter()
        .any(|(_, asm)| asm.lines().any(|line| line.contains("@pageoff")));
    assert!(
        has_page && has_pageoff,
        "arm64_apple corpus must emit @page and @pageoff relocations"
    );

    let tls_asm = compiled
        .iter()
        .find_map(|(name, asm)| (name == "tls.ssa").then_some(asm.as_str()))
        .expect("tls.ssa must be compiled for arm64_apple");
    let tlvp_lines = tls_asm
        .lines()
        .filter(|line| line.contains("@tlvppage"))
        .collect_vec();
    assert_eq!(
        tlvp_lines,
        vec![
            "\tadrp\tx0, _i@tlvppage",
            "\tldr\tx0, [x0, _i@tlvppageoff]",
            "\tadrp\tx0, _i@tlvppage",
            "\tldr\tx0, [x0, _i@tlvppageoff]",
            "\tadrp\tx0, _i@tlvppage",
            "\tldr\tx0, [x0, _i@tlvppageoff]",
            "\tadrp\tx0, _x@tlvppage",
            "\tldr\tx0, [x0, _x@tlvppageoff]",
            "\tadrp\tx0, _x@tlvppage",
            "\tldr\tx0, [x0, _x@tlvppageoff]",
            "\tadrp\tx0, _x@tlvppage",
            "\tldr\tx0, [x0, _x@tlvppageoff]",
            "\tadrp\tx0, _x@tlvppage",
            "\tldr\tx0, [x0, _x@tlvppageoff]",
        ]
    );

    // Verify token-boundary matching distinguishes register operands from identifiers and comments.
    let probe_asm = concat!(
        "_fn_x18:\n",
        "L18:\n",
        "\tbl\t_helper_w18\n",
        "\tmov\tx18, x0\n",
        "\tadd\tw18, w0, #1\n",
        "\tstr\tx17, [x18]\n",
        "\tldr\tx0, [x18, #16]!\n",
        "/* note */ \tmov\tx18, x0\n",
        ".p2align 2; \tmov\tx18, x1\n",
        "/* x18 */ \tmov\tx0, x1\n",
    );
    assert_eq!(
        find_register_token_uses(probe_asm, &["x18", "w18"]),
        vec![
            (4, "\tmov\tx18, x0".to_string()),
            (5, "\tadd\tw18, w0, #1".to_string()),
            (6, "\tstr\tx17, [x18]".to_string()),
            (7, "\tldr\tx0, [x18, #16]!".to_string()),
            (8, "/* note */ \tmov\tx18, x0".to_string()),
            (9, ".p2align 2; \tmov\tx18, x1".to_string()),
        ]
    );

    let x18_violations = compiled
        .iter()
        .flat_map(|(name, asm)| {
            find_register_token_uses(asm, &["x18", "w18"])
                .into_iter()
                .map(move |(line_no, line)| format!("{name}:{line_no}: {line}"))
                .collect_vec()
        })
        .collect_vec();
    assert_eq!(x18_violations, Vec::<String>::new());

    // Exercise the large-frame store scratch path where ELF uses x18 and Apple must avoid x18/w18.
    let hi_offset_store_src = concat!(
        "export function w $hi_off_store(w %v) {\n",
        "@start\n",
        "\t%pad =l alloc8 40000\n",
        "\tcall $sink(l %pad)\n",
        "\tret %v\n",
        "}\n",
    );
    let mut elf_hi_bytes = Vec::new();
    compile_source(
        hi_offset_store_src,
        "hi_off_store.ssa",
        TargetKind::Arm64,
        CompileOptions::default(),
        &mut elf_hi_bytes,
    )
    .expect("arm64 ELF high-offset store must compile");
    let elf_hi_asm = String::from_utf8(elf_hi_bytes).expect("arm64 ELF assembly must be UTF-8");
    assert_eq!(
        find_register_token_uses(&elf_hi_asm, &["x18", "w18"]),
        vec![
            (10, "\tmov\tx18, #40024".to_string()),
            (11, "\tadd\tx18, x29, x18".to_string()),
            (12, "\tstr\tx19, [x18]".to_string()),
        ]
    );

    let (_, apple_hi_asm) = compile_and_assemble_fixture(
        work.path(),
        &clang,
        "aarch64-apple-darwin",
        ExpectedObjFormat::MachO64 {
            cpu_type: CPU_TYPE_ARM64,
        },
        TargetKind::Arm64Apple,
        "hi_off_store.ssa",
        hi_offset_store_src,
    )
    .expect("arm64_apple high-offset store must compile and assemble");
    assert_eq!(
        find_register_token_uses(&apple_hi_asm, &["x18", "w18"]),
        Vec::<(usize, String)>::new(),
        "arm64_apple high-offset store must not emit x18/w18:\n{apple_hi_asm}"
    );
}

#[test]
fn amd64_win_56_of_56_clang_and_abi() {
    let clang = clang_bin();
    let work = tempdir().expect("create tempdir for amd64_win assembly");
    let fixtures = collect_active_fixtures();

    let (skipped, active): (Vec<_>, Vec<_>) = fixtures
        .into_iter()
        .partition(|(_, src)| common::is_skipped(src, TargetKind::Amd64Win.name()));
    let skipped_names = skipped.into_iter().map(|(name, _)| name).collect_vec();
    assert_eq!(
        (active.len(), skipped_names),
        (
            56,
            vec![
                "conaddr.ssa".to_string(),
                "dark.ssa".to_string(),
                "tls.ssa".to_string(),
            ]
        )
    );

    let compiled = compile_and_assemble_corpus(
        work.path(),
        &clang,
        "x86_64-pc-windows-gnu",
        ExpectedObjFormat::PeCoffAmd64,
        TargetKind::Amd64Win,
        &active,
    )
    .unwrap_or_else(|errs| panic!("amd64_win failures:\n{}", errs.join("\n")));
    assert_eq!(compiled.len(), 56);

    let compiled_fns = compiled
        .iter()
        .map(|(name, asm)| {
            let fns = split_emitted_functions(asm);
            assert!(
                !fns.is_empty(),
                "{name}: split_emitted_functions must find at least one function"
            );
            (name.as_str(), fns)
        })
        .collect_vec();

    let missing_endbr64 = compiled_fns
        .iter()
        .flat_map(|(name, fns)| {
            fns.iter()
                .filter_map(move |(fn_name, fn_lines)| {
                    let label = format!("{fn_name}:");
                    let label_pos = fn_lines.iter().position(|line| *line == label);
                    let first_ins = label_pos.and_then(|pos| fn_lines.get(pos + 1)).copied();
                    (first_ins != Some("\tendbr64")).then(|| {
                        format!(
                            "{name}::{fn_name}: expected '\\tendbr64' prologue, got {first_ins:?}"
                        )
                    })
                })
                .collect_vec()
        })
        .collect_vec();
    assert_eq!(missing_endbr64, Vec::<String>::new());

    let mut exact_32b_shadow_calls = 0usize;
    let shadow_violations = compiled_fns
        .iter()
        .flat_map(|(name, fns)| {
            fns.iter()
                .flat_map(|(fn_name, fn_lines)| {
                    let has_local_frame = fn_lines.iter().any(|line| has_negative_rbp_ref(line));
                    let body_start = fn_lines
                        .iter()
                        .position(|line| line.trim() == "movq %rsp, %rbp")
                        .map_or(0, |rbp_pos| {
                            let after_rbp = rbp_pos + 1;
                            let has_prologue_sub = has_local_frame
                                && fn_lines.get(after_rbp).is_some_and(|line| {
                                    parse_rsp_sub_imm(line).is_some_and(|n| n > 0)
                                });
                            if has_prologue_sub {
                                after_rbp + 1
                            } else {
                                after_rbp
                            }
                        });

                    let call_indices = fn_lines
                        .iter()
                        .enumerate()
                        .filter_map(|(idx, line)| line.trim().starts_with("callq ").then_some(idx))
                        .collect_vec();

                    call_indices
                        .into_iter()
                        .filter_map(|call_idx| {
                            let is_block_boundary = |line: &str| {
                                let t = line.trim();
                                t.ends_with(':')
                                    || t.starts_with("callq ")
                                    || t.starts_with("pushq ")
                                    || t == "ret"
                                    || t == "leave"
                                    || t == "ud2"
                                    || t.starts_with('j')
                            };

                            let scan_start = body_start.min(call_idx);
                            let alloc = fn_lines[scan_start..call_idx]
                                .iter()
                                .rev()
                                .take_while(|line| !is_block_boundary(line))
                                .find_map(|line| parse_rsp_sub_imm(line).filter(|&n| n > 0));

                            let restore = fn_lines[call_idx + 1..]
                                .iter()
                                .take_while(|line| !is_block_boundary(line))
                                .find_map(|line| parse_rsp_sub_imm(line).filter(|&n| n < 0));

                            match (alloc, restore) {
                                (Some(a), Some(r)) if a >= 32 && a % 16 == 0 && r == -a => {
                                    if a == 32 {
                                        exact_32b_shadow_calls += 1;
                                    }
                                    None
                                }
                                other => Some(format!(
                                    "{name}::{fn_name}: callq at line {call_idx} missing balanced >=32B shadow space (alloc, restore) = {other:?}"
                                )),
                            }
                        })
                        .collect_vec()
                })
                .collect_vec()
        })
        .collect_vec();
    assert_eq!(shadow_violations, Vec::<String>::new());
    assert!(
        exact_32b_shadow_calls > 0,
        "corpus must exercise 32-byte Win64 shadow-space calls"
    );

    let (rsi_pushes, rdi_pushes, callee_save_violations) = compiled_fns.iter().fold(
        (0usize, 0usize, Vec::new()),
        |(mut rsi_total, mut rdi_total, mut errs), (name, fns)| {
            fns.iter().for_each(|(fn_name, fn_lines)| {
                let ret_count = fn_lines.iter().filter(|line| **line == "\tret").count();
                [
                    ("%rsi", &["%rsi", "%esi", "%si", "%sil"][..], &mut rsi_total),
                    ("%rdi", &["%rdi", "%edi", "%di", "%dil"][..], &mut rdi_total),
                ]
                .into_iter()
                .for_each(|(reg, subregs, total)| {
                    let push_line = format!("\tpushq {reg}");
                    let pop_line = format!("\tpopq {reg}");
                    let pushes = fn_lines.iter().filter(|line| **line == push_line).count();
                    let pops = fn_lines.iter().filter(|line| **line == pop_line).count();
                    *total += pushes;
                    let balanced =
                        (pushes == 0 && pops == 0) || (pushes == 1 && pops == ret_count);
                    if !balanced {
                        errs.push(format!(
                            "{name}::{fn_name}: unbalanced {reg} save/restore (push={pushes}, pop={pops}, ret={ret_count})"
                        ));
                    }
                    let body_asm = fn_lines
                        .iter()
                        .copied()
                        .filter(|line| *line != push_line && *line != pop_line)
                        .join("\n");
                    let body_uses = find_register_token_uses(&body_asm, subregs);
                    if !body_uses.is_empty() && pushes != 1 {
                        errs.push(format!(
                            "{name}::{fn_name}: uses {reg} subregister without prologue pushq {reg} (push={pushes}, uses={body_uses:?})"
                        ));
                    }
                });
            });
            (rsi_total, rdi_total, errs)
        },
    );
    assert_eq!(callee_save_violations, Vec::<String>::new());
    assert!(
        rsi_pushes > 0 && rdi_pushes > 0,
        "Win64 corpus must exercise both RSI and RDI callee-save push/pop (rsi={rsi_pushes}, rdi={rdi_pushes})"
    );

    let elf_local_labels = compiled
        .iter()
        .flat_map(|(name, asm)| {
            asm.lines()
                .filter(|line| {
                    let code = strip_line_comments(line);
                    code.trim_start().starts_with(".L")
                        || code.contains(".Lbb")
                        || code.contains(".Lfp")
                })
                .map(move |line| format!("{name}: {line}"))
                .collect_vec()
        })
        .collect_vec();
    assert_eq!(elf_local_labels, Vec::<String>::new());

    let has_win_local_labels = compiled.iter().any(|(_, asm)| {
        asm.lines()
            .any(|line| line.starts_with("Lbb") && line.ends_with(':'))
    });
    assert!(
        has_win_local_labels,
        "amd64_win corpus must emit Lbb local labels"
    );

    let has_rodata_fp_pool = compiled.iter().any(|(_, asm)| {
        asm.lines().any(|line| line.trim() == ".section .rodata")
            && asm
                .lines()
                .any(|line| line.starts_with("Lfp") && line.ends_with(':'))
    });
    assert!(
        has_rodata_fp_pool,
        "amd64_win corpus must emit .rodata FP pools with Lfp labels"
    );

    let forbidden_non_pe_sections = compiled
        .iter()
        .flat_map(|(name, asm)| {
            asm.lines()
                .filter(|line| {
                    line.contains("__TEXT,__literal") || line.contains(".note.GNU-stack")
                })
                .map(move |line| format!("{name}: {line}"))
                .collect_vec()
        })
        .collect_vec();
    assert_eq!(forbidden_non_pe_sections, Vec::<String>::new());

    let seh_directives = compiled
        .iter()
        .flat_map(|(name, asm)| {
            asm.lines()
                .filter(|line| line.contains(".seh_"))
                .map(move |line| format!("{name}: {line}"))
                .collect_vec()
        })
        .collect_vec();
    assert_eq!(seh_directives, Vec::<String>::new());

    let live_src = concat!(
        "export function d $keep_fp(d %x) {\n",
        "@start\n",
        "\tcall $noop()\n",
        "\tret %x\n",
        "}\n",
    );
    let dbg_buf = SharedBuf::default();
    let mut dbg_asm_out = Vec::new();
    compile_source(
        live_src,
        "win64_live_void_call.ssa",
        TargetKind::Amd64Win,
        CompileOptions {
            debug_flags: DebugFlags::parse("L"),
            debug_writer: Some(Box::new(dbg_buf.clone())),
        },
        &mut dbg_asm_out,
    )
    .expect("compile amd64_win void call with -dL");
    assert_eq!(dbg_asm_out, Vec::<u8>::new());
    assert_eq!(
        dbg_buf.snapshot(),
        concat!(
            "**** Function keep_fp ****\n",
            "> Liveness analysis:\n",
            "\tstart     in:   [ ]\n",
            "\t          out:  [ ]\n",
            "\t          gen:  [ x ]\n",
            "\t          live: 7 16\n",
            "\n",
        )
    );
}
