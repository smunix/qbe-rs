use std::ffi::OsString;
use std::fs::{self, File};
use std::io::{self, BufWriter, Read, Write};
use std::path::PathBuf;
use std::process::ExitCode;
use std::str::FromStr;
use std::sync::{Arc, Mutex};

use clap::{ArgAction, Parser};
use qbe_driver::{
    CompileOptions, CompileSession, DebugFlags, TargetKind, format_target_list, parse_debug_flags,
};

#[derive(Debug, Parser)]
#[command(
    name = "qbe",
    disable_help_flag = true,
    disable_version_flag = true,
    no_binary_name = false
)]
struct Cli {
    #[arg(
        short = 'h',
        long = "help",
        action = ArgAction::SetTrue,
        overrides_with = "help"
    )]
    help: bool,

    #[arg(short = 'o', value_name = "file", overrides_with = "output")]
    output: Option<String>,

    #[arg(short = 't', value_name = "target", action = ArgAction::Append)]
    target: Vec<String>,

    #[arg(short = 'd', value_name = "flags", action = ArgAction::Append)]
    debug: Vec<String>,

    #[arg(value_name = "file")]
    files: Vec<String>,
}

enum TargetSelection {
    Query(TargetKind),
    Compile(TargetKind),
}

#[derive(Clone, Default)]
struct SharedDebugBuffer(Arc<Mutex<Vec<u8>>>);

impl SharedDebugBuffer {
    fn drain_into(&self, out: &mut dyn Write) -> io::Result<()> {
        let mut guard = self.0.lock().expect("lock debug buffer");
        if !guard.is_empty() {
            out.write_all(&guard)?;
            guard.clear();
        }
        Ok(())
    }
}

impl Write for SharedDebugBuffer {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        let mut guard = self.0.lock().expect("lock debug buffer");
        guard.extend_from_slice(buf);
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn write_usage(prog: &str, out: &mut dyn Write) -> io::Result<()> {
    let default_target = TargetKind::default_for_host();
    let targets = format_target_list(default_target);
    writeln!(out, "{prog} [OPTIONS] {{file.ssa, -}}")?;
    writeln!(out, "\t{:<11} prints this help", "-h")?;
    writeln!(out, "\t{:<11} output to file", "-o file")?;
    writeln!(out, "\t{:<11} generate for a target among:", "-t <target>")?;
    writeln!(out, "\t{:<11} {targets}", "")?;
    writeln!(out, "\t{:<11} dump debug information", "-d <flags>")
}

fn resolve_target(specs: &[String]) -> Result<TargetSelection, String> {
    let initial = TargetKind::default_for_host();
    let result = specs.iter().try_fold(initial, |active, spec| {
        if spec == "?" {
            return Err(Ok(active));
        }
        TargetKind::from_str(spec).map_err(|_| Err(format!("unknown target '{spec}'")))
    });

    match result {
        Ok(kind) => Ok(TargetSelection::Compile(kind)),
        Err(Ok(queried)) => Ok(TargetSelection::Query(queried)),
        Err(Err(msg)) => Err(msg),
    }
}

enum OutputSink<'a> {
    Stdout(&'a mut dyn Write),
    File {
        path: PathBuf,
        writer: BufWriter<File>,
        unlink_on_error: bool,
    },
}

impl OutputSink<'_> {
    fn as_writer(&mut self) -> &mut dyn Write {
        match self {
            Self::Stdout(w) => *w,
            Self::File { writer, .. } => writer,
        }
    }

    fn flush_all(&mut self) -> io::Result<()> {
        self.as_writer().flush()
    }

    fn remove_on_error(self) {
        if let Self::File {
            path,
            writer,
            unlink_on_error,
        } = self
        {
            drop(writer);
            if unlink_on_error {
                let _ = fs::remove_file(path);
            }
        }
    }
}

fn read_input_source(path: &str, stdin: &mut dyn Read) -> Result<(String, String), String> {
    if path == "-" {
        let mut buf = String::new();
        stdin
            .read_to_string(&mut buf)
            .map_err(|e| format!("cannot read '-': {e}"))?;
        Ok(("-".to_string(), buf))
    } else {
        let src = fs::read_to_string(path).map_err(|e| {
            if e.kind() == io::ErrorKind::InvalidData {
                format!("cannot read '{path}': {e}")
            } else {
                format!("cannot open '{path}'")
            }
        })?;
        Ok((path.to_string(), src))
    }
}

fn run_cli<I, T>(
    args: I,
    stdin: &mut dyn Read,
    stdout: &mut dyn Write,
    stderr: &mut dyn Write,
) -> ExitCode
where
    I: IntoIterator<Item = T>,
    T: Into<OsString> + Clone,
{
    let raw_args: Vec<OsString> = args.into_iter().map(Into::into).collect();
    let prog = raw_args.first().and_then(|s| s.to_str()).unwrap_or("qbe");

    let cli = match Cli::try_parse_from(&raw_args) {
        Ok(parsed) => parsed,
        Err(_) => {
            let _ = write_usage(prog, stderr);
            return ExitCode::FAILURE;
        }
    };

    if cli.help {
        let _ = write_usage(prog, stdout);
        return ExitCode::SUCCESS;
    }

    let target = match resolve_target(&cli.target) {
        Ok(TargetSelection::Query(kind)) => {
            let _ = writeln!(stdout, "{}", kind.name());
            return ExitCode::SUCCESS;
        }
        Ok(TargetSelection::Compile(kind)) => kind,
        Err(msg) => {
            let _ = writeln!(stderr, "{msg}");
            return ExitCode::FAILURE;
        }
    };

    let debug_flags = cli
        .debug
        .iter()
        .fold(DebugFlags::NONE, |acc, spec| acc | parse_debug_flags(spec));

    let debug_buf = SharedDebugBuffer::default();
    let opts = CompileOptions {
        debug_flags,
        debug_writer: if debug_flags.any() {
            Some(Box::new(debug_buf.clone()))
        } else {
            None
        },
    };

    let mut sink = match cli.output.as_deref() {
        None | Some("-") => OutputSink::Stdout(stdout),
        Some(path) => match File::create(path) {
            Ok(file) => {
                let path = PathBuf::from(path);
                // Only unlink non-symlink regular files so special files and symlinks are never removed.
                let unlink_on_error = fs::symlink_metadata(&path)
                    .map(|m| m.is_file())
                    .unwrap_or(false);
                OutputSink::File {
                    path,
                    writer: BufWriter::new(file),
                    unlink_on_error,
                }
            }
            Err(_) => {
                let _ = writeln!(stderr, "cannot open '{path}'");
                return ExitCode::FAILURE;
            }
        },
    };

    let input_files: Vec<String> = if cli.files.is_empty() {
        vec!["-".to_string()]
    } else {
        cli.files
    };

    let mut session = CompileSession::new(target, opts);
    let compile_res = input_files
        .iter()
        .try_for_each(|path| -> Result<(), String> {
            let (display_name, src) = read_input_source(path, stdin)?;
            let module = session
                .parse_unit(&src, &display_name)
                .map_err(|e| e.to_string())?;
            session
                .compile_unit(module, sink.as_writer())
                .map_err(|e| e.to_string())
        })
        .and_then(|()| session.finish(sink.as_writer()).map_err(|e| e.to_string()))
        .and_then(|()| sink.flush_all().map_err(|e| e.to_string()));

    let _ = debug_buf.drain_into(stderr);

    match compile_res {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            sink.remove_on_error();
            let _ = writeln!(stderr, "{msg}");
            ExitCode::FAILURE
        }
    }
}

fn main() -> ExitCode {
    let mut stdin = io::stdin().lock();
    let mut stdout = io::stdout().lock();
    let mut stderr = io::stderr().lock();
    run_cli(std::env::args_os(), &mut stdin, &mut stdout, &mut stderr)
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::io::Cursor;
    use std::path::{Path, PathBuf};
    use std::process::ExitCode;

    use itertools::Itertools;
    use qbe_driver::TargetKind;
    use tempfile::tempdir;

    use crate::run_cli;

    fn workspace_root() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .expect("crates/qbe-cli has workspace root ancestor")
            .to_path_buf()
    }

    const EXPECTED_ID_ASM: &str = concat!(
        ".text\n",
        ".balign 16\n",
        ".globl id\n",
        "id:\n",
        "\thint\t#34\n",
        "\tstp\tx29, x30, [sp, -16]!\n",
        "\tmov\tx29, sp\n",
        "\tldp\tx29, x30, [sp], 16\n",
        "\tret\n",
        ".type id, @function\n",
        ".size id, .-id\n",
        "/* end function id */\n\n",
        ".section .note.GNU-stack,\"\",@progbits\n",
    );

    const EXPECTED_DPN: &str = concat!(
        "**** Function dbg_add ****\n",
        "> After parsing:\n",
        "function $dbg_add() {\n",
        "@start\n",
        "\t%a =w par\n",
        "\t%b =w par\n",
        "\tdbgloc 10, 4\n",
        "\t%r =w add %a, %b\n",
        "\tdbgloc 11, 0\n",
        "\tretw %r\n",
        "}\n",
        "\n> Dominators:\n",
        "\n> After SSA construction:\n",
        "function $dbg_add() {\n",
        "@start\n",
        "\t%a =w par\n",
        "\t%b =w par\n",
        "\tdbgloc 10, 4\n",
        "\t%r =w add %a, %b\n",
        "\tdbgloc 11, 0\n",
        "\tretw %r\n",
        "}\n\n",
    );

    fn expected_help_text() -> String {
        let default_tgt = TargetKind::default_for_host();
        let expected_targets = TargetKind::ALL
            .iter()
            .map(|&t| {
                if t == default_tgt {
                    format!("{} (default)", t.name())
                } else {
                    t.name().to_string()
                }
            })
            .join(", ");
        format!(
            "qbe [OPTIONS] {{file.ssa, -}}\n\
             \t-h          prints this help\n\
             \t-o file     output to file\n\
             \t-t <target> generate for a target among:\n\
             \t            {expected_targets}\n\
             \t-d <flags>  dump debug information\n"
        )
    }

    #[test]
    fn cli_flags_and_attached_short_opts() {
        let mut stdout = Vec::new();
        let mut stderr = Vec::new();
        let code = run_cli(
            ["qbe", "-t?"],
            &mut Cursor::new(Vec::<u8>::new()),
            &mut stdout,
            &mut stderr,
        );
        assert_eq!(code, ExitCode::SUCCESS);
        assert_eq!(
            String::from_utf8(stdout).unwrap(),
            format!("{}\n", TargetKind::default_for_host().name())
        );
        assert_eq!(String::from_utf8(stderr).unwrap(), "");

        let mut stdout = Vec::new();
        let mut stderr = Vec::new();
        let code = run_cli(
            ["qbe", "-h"],
            &mut Cursor::new(Vec::<u8>::new()),
            &mut stdout,
            &mut stderr,
        );
        let expected_help = expected_help_text();
        assert_eq!(code, ExitCode::SUCCESS);
        assert_eq!(String::from_utf8(stdout).unwrap(), expected_help);
        assert_eq!(String::from_utf8(stderr).unwrap(), "");

        let mut stdout = Vec::new();
        let mut stderr = Vec::new();
        let code = run_cli(
            ["qbe", "-t", "bogus"],
            &mut Cursor::new(Vec::<u8>::new()),
            &mut stdout,
            &mut stderr,
        );
        assert_eq!(code, ExitCode::FAILURE);
        assert_eq!(String::from_utf8(stdout).unwrap(), "");
        assert_eq!(
            String::from_utf8(stderr).unwrap(),
            "unknown target 'bogus'\n"
        );

        let dbg_file = workspace_root().join("tests/extensions/dbg_file_loc.ssa");
        let mut stdout = Vec::new();
        let mut stderr = Vec::new();
        let code = run_cli(
            ["qbe", "-tarm64", "-o-", "-dPN", dbg_file.to_str().unwrap()],
            &mut Cursor::new(Vec::<u8>::new()),
            &mut stdout,
            &mut stderr,
        );
        assert_eq!(code, ExitCode::SUCCESS);
        assert_eq!(String::from_utf8(stdout).unwrap(), "");
        assert_eq!(String::from_utf8(stderr).unwrap(), EXPECTED_DPN);

        let stdin_src = "export function w $id(w %x) {\n@start\n\tret %x\n}\n";
        let mut stdout = Vec::new();
        let mut stderr = Vec::new();
        let code = run_cli(
            ["qbe", "-tarm64", "-o-"],
            &mut Cursor::new(stdin_src.as_bytes()),
            &mut stdout,
            &mut stderr,
        );
        assert_eq!(code, ExitCode::SUCCESS);
        assert_eq!(String::from_utf8(stdout).unwrap(), EXPECTED_ID_ASM);
        assert_eq!(String::from_utf8(stderr).unwrap(), "");

        let dir = tempdir().expect("create temp dir");
        let mf_a = workspace_root().join("tests/extensions/multifile_a.ssa");
        let mf_b = workspace_root().join("tests/extensions/multifile_b.ssa");
        let ok_out = dir.path().join("merged.s");

        let mut stdout = Vec::new();
        let mut stderr = Vec::new();
        let code = run_cli(
            [
                "qbe",
                "-t",
                "arm64",
                "-o",
                ok_out.to_str().unwrap(),
                mf_a.to_str().unwrap(),
                mf_b.to_str().unwrap(),
            ],
            &mut Cursor::new(Vec::<u8>::new()),
            &mut stdout,
            &mut stderr,
        );
        assert_eq!(code, ExitCode::SUCCESS);
        assert_eq!(String::from_utf8(stdout).unwrap(), "");
        assert_eq!(String::from_utf8(stderr).unwrap(), "");
        let expected_merged = concat!(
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
        assert_eq!(fs::read_to_string(&ok_out).unwrap(), expected_merged);

        let bad_file = dir.path().join("bad.ssa");
        fs::write(&bad_file, "function $broken() {\n}\n").expect("write bad.ssa");
        let partial_out = dir.path().join("partial.s");

        let mut stdout = Vec::new();
        let mut stderr = Vec::new();
        let code = run_cli(
            [
                "qbe",
                "-t",
                "arm64",
                "-o",
                partial_out.to_str().unwrap(),
                mf_a.to_str().unwrap(),
                bad_file.to_str().unwrap(),
            ],
            &mut Cursor::new(Vec::<u8>::new()),
            &mut stdout,
            &mut stderr,
        );
        assert_eq!(code, ExitCode::FAILURE);
        assert_eq!(String::from_utf8(stdout).unwrap(), "");
        assert_eq!(
            String::from_utf8(stderr).unwrap(),
            format!(
                "{}:2: parse error: empty function body\n",
                bad_file.display()
            )
        );
        assert!(!partial_out.exists());

        let mut stdout = Vec::new();
        let mut stderr = Vec::new();
        let code = run_cli(
            ["qbe", "-z"],
            &mut Cursor::new(Vec::<u8>::new()),
            &mut stdout,
            &mut stderr,
        );
        assert_eq!(code, ExitCode::FAILURE);
        assert_eq!(String::from_utf8(stdout).unwrap(), "");
        assert_eq!(String::from_utf8(stderr).unwrap(), expected_help);

        let mut stdout = Vec::new();
        let mut stderr = Vec::new();
        let code = run_cli(
            ["qbe", "-t", "rv64", "-t?"],
            &mut Cursor::new(Vec::<u8>::new()),
            &mut stdout,
            &mut stderr,
        );
        assert_eq!(code, ExitCode::SUCCESS);
        assert_eq!(String::from_utf8(stdout).unwrap(), "rv64\n");
        assert_eq!(String::from_utf8(stderr).unwrap(), "");

        let missing_in = dir.path().join("does_not_exist.ssa");
        let missing_out = dir.path().join("should_be_removed.s");
        let mut stdout = Vec::new();
        let mut stderr = Vec::new();
        let code = run_cli(
            [
                "qbe",
                "-t",
                "arm64",
                "-o",
                missing_out.to_str().unwrap(),
                missing_in.to_str().unwrap(),
            ],
            &mut Cursor::new(Vec::<u8>::new()),
            &mut stdout,
            &mut stderr,
        );
        assert_eq!(code, ExitCode::FAILURE);
        assert_eq!(String::from_utf8(stdout).unwrap(), "");
        assert_eq!(
            String::from_utf8(stderr).unwrap(),
            format!("cannot open '{}'\n", missing_in.display())
        );
        assert!(!missing_out.exists());
    }

    #[test]
    fn cli_repeated_output_and_help_flags() {
        let dir = tempdir().expect("create temp dir");
        let src_file = dir.path().join("id.ssa");
        fs::write(
            &src_file,
            "export function w $id(w %x) {\n@start\n\tret %x\n}\n",
        )
        .expect("write id.ssa");
        let out_a = dir.path().join("a.s");
        let out_b = dir.path().join("b.s");

        let mut stdout = Vec::new();
        let mut stderr = Vec::new();
        let code = run_cli(
            [
                "qbe",
                "-tarm64",
                "-o",
                out_a.to_str().unwrap(),
                "-o",
                out_b.to_str().unwrap(),
                src_file.to_str().unwrap(),
            ],
            &mut Cursor::new(Vec::<u8>::new()),
            &mut stdout,
            &mut stderr,
        );
        assert_eq!(code, ExitCode::SUCCESS);
        assert_eq!(String::from_utf8(stdout).unwrap(), "");
        assert_eq!(String::from_utf8(stderr).unwrap(), "");
        assert!(!out_a.exists());
        assert_eq!(fs::read_to_string(&out_b).unwrap(), EXPECTED_ID_ASM);

        let mut stdout = Vec::new();
        let mut stderr = Vec::new();
        let code = run_cli(
            [
                "qbe",
                "-tarm64",
                "-o",
                out_a.to_str().unwrap(),
                "-o",
                "-",
                src_file.to_str().unwrap(),
            ],
            &mut Cursor::new(Vec::<u8>::new()),
            &mut stdout,
            &mut stderr,
        );
        assert_eq!(code, ExitCode::SUCCESS);
        assert_eq!(String::from_utf8(stdout).unwrap(), EXPECTED_ID_ASM);
        assert_eq!(String::from_utf8(stderr).unwrap(), "");
        assert!(!out_a.exists());

        let mut stdout = Vec::new();
        let mut stderr = Vec::new();
        let code = run_cli(
            ["qbe", "-h", "-h"],
            &mut Cursor::new(Vec::<u8>::new()),
            &mut stdout,
            &mut stderr,
        );
        assert_eq!(code, ExitCode::SUCCESS);
        assert_eq!(String::from_utf8(stdout).unwrap(), expected_help_text());
        assert_eq!(String::from_utf8(stderr).unwrap(), "");
    }

    #[test]
    fn cli_positional_stdin_space_output_and_repeated_debug() {
        let stdin_src = "export function w $id(w %x) {\n@start\n\tret %x\n}\n";

        let mut stdout = Vec::new();
        let mut stderr = Vec::new();
        let code = run_cli(
            ["qbe", "-tarm64", "-"],
            &mut Cursor::new(stdin_src.as_bytes()),
            &mut stdout,
            &mut stderr,
        );
        assert_eq!(code, ExitCode::SUCCESS);
        assert_eq!(String::from_utf8(stdout).unwrap(), EXPECTED_ID_ASM);
        assert_eq!(String::from_utf8(stderr).unwrap(), "");

        let mut stdout = Vec::new();
        let mut stderr = Vec::new();
        let code = run_cli(
            ["qbe", "-tarm64", "-o", "-", "-"],
            &mut Cursor::new(stdin_src.as_bytes()),
            &mut stdout,
            &mut stderr,
        );
        assert_eq!(code, ExitCode::SUCCESS);
        assert_eq!(String::from_utf8(stdout).unwrap(), EXPECTED_ID_ASM);
        assert_eq!(String::from_utf8(stderr).unwrap(), "");

        let dbg_file = workspace_root().join("tests/extensions/dbg_file_loc.ssa");
        let mut stdout = Vec::new();
        let mut stderr = Vec::new();
        let code = run_cli(
            [
                "qbe",
                "-tarm64",
                "-o",
                "-",
                "-d",
                "P",
                "-d",
                "N",
                dbg_file.to_str().unwrap(),
            ],
            &mut Cursor::new(Vec::<u8>::new()),
            &mut stdout,
            &mut stderr,
        );
        assert_eq!(code, ExitCode::SUCCESS);
        assert_eq!(String::from_utf8(stdout).unwrap(), "");
        assert_eq!(String::from_utf8(stderr).unwrap(), EXPECTED_DPN);
    }

    #[test]
    fn cli_invalid_utf8_and_non_regular_output() {
        let dir = tempdir().expect("create temp dir");
        let bad_utf8 = dir.path().join("bad_utf8.ssa");
        fs::write(&bad_utf8, [0xffu8, 0xfe]).expect("write invalid utf-8 bytes");
        let out_file = dir.path().join("utf8_out.s");

        let mut stdout = Vec::new();
        let mut stderr = Vec::new();
        let code = run_cli(
            [
                "qbe",
                "-tarm64",
                "-o",
                out_file.to_str().unwrap(),
                bad_utf8.to_str().unwrap(),
            ],
            &mut Cursor::new(Vec::<u8>::new()),
            &mut stdout,
            &mut stderr,
        );
        assert_eq!(code, ExitCode::FAILURE);
        assert_eq!(String::from_utf8(stdout).unwrap(), "");
        assert_eq!(
            String::from_utf8(stderr).unwrap(),
            format!(
                "cannot read '{}': stream did not contain valid UTF-8\n",
                bad_utf8.display()
            )
        );
        assert!(!out_file.exists());

        #[cfg(unix)]
        {
            let bad_ssa = dir.path().join("broken.ssa");
            fs::write(&bad_ssa, "function $broken() {\n}\n").expect("write broken.ssa");
            let mut stdout = Vec::new();
            let mut stderr = Vec::new();
            let code = run_cli(
                [
                    "qbe",
                    "-tarm64",
                    "-o",
                    "/dev/null",
                    bad_ssa.to_str().unwrap(),
                ],
                &mut Cursor::new(Vec::<u8>::new()),
                &mut stdout,
                &mut stderr,
            );
            assert_eq!(code, ExitCode::FAILURE);
            assert_eq!(String::from_utf8(stdout).unwrap(), "");
            assert_eq!(
                String::from_utf8(stderr).unwrap(),
                format!(
                    "{}:2: parse error: empty function body\n",
                    bad_ssa.display()
                )
            );
            assert!(Path::new("/dev/null").exists());

            let target_file = dir.path().join("symlink_target.s");
            fs::write(&target_file, "initial").expect("write symlink target");
            let symlink_out = dir.path().join("out_link.s");
            std::os::unix::fs::symlink(&target_file, &symlink_out).expect("create output symlink");

            let mut stdout = Vec::new();
            let mut stderr = Vec::new();
            let code = run_cli(
                [
                    "qbe",
                    "-tarm64",
                    "-o",
                    symlink_out.to_str().unwrap(),
                    bad_ssa.to_str().unwrap(),
                ],
                &mut Cursor::new(Vec::<u8>::new()),
                &mut stdout,
                &mut stderr,
            );
            assert_eq!(code, ExitCode::FAILURE);
            assert_eq!(String::from_utf8(stdout).unwrap(), "");
            assert_eq!(
                String::from_utf8(stderr).unwrap(),
                format!(
                    "{}:2: parse error: empty function body\n",
                    bad_ssa.display()
                )
            );
            assert!(symlink_out.symlink_metadata().is_ok());
            assert!(
                symlink_out
                    .symlink_metadata()
                    .expect("read symlink metadata")
                    .file_type()
                    .is_symlink()
            );
            assert!(target_file.exists());
        }
    }
}
