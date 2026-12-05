//! Stateful multi-file compilation session and pipeline orchestration.

pub mod debug;
pub mod pipeline;
pub mod session;

pub use debug::{emit_debug_epilogue, emit_parse_debug, parse_debug_flags, with_debug_ctx};
pub use pipeline::{bind_target_regs, run_function_pipeline};
pub use qbe_ir::{
    CfgInfo, CompileError, DebugCtx, DebugFlags, DebugSink, EmitContext, Module, ModuleItem,
    ParseErrorKind, RegInfo, TargetKind, TargetSpec,
};
pub use session::{
    CompileOptions, CompileSession, SessionState, compile_source, format_target_list,
};

#[cfg(test)]
mod tests {
    use std::fs;
    use std::io::{self, Write};
    use std::path::{Path, PathBuf};
    use std::sync::{Arc, Mutex};

    use qbe_ir::{CompileError, DebugFlags, Fn, IndexVec, Lnk, ParseErrorKind, TargetKind};
    use qbe_target::Target;

    use crate::{
        CompileOptions, CompileSession, SessionState, compile_source, run_function_pipeline,
    };

    #[derive(Clone, Default)]
    struct SharedBuf(Arc<Mutex<Vec<u8>>>);

    impl SharedBuf {
        fn snapshot(&self) -> String {
            let guard = self.0.lock().expect("lock shared buffer");
            String::from_utf8(guard.clone()).expect("valid utf-8 debug output")
        }
    }

    impl Write for SharedBuf {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            let mut guard = self.0.lock().expect("lock shared buffer");
            guard.extend_from_slice(buf);
            Ok(buf.len())
        }

        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    fn workspace_root() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .expect("crates/qbe-driver has workspace root ancestor")
            .to_path_buf()
    }

    #[test]
    fn session_multifile_shared_emit_ctx() {
        let ext_dir = workspace_root().join("tests/extensions");
        let src_a = fs::read_to_string(ext_dir.join("multifile_a.ssa")).expect("read multifile_a");
        let src_b = fs::read_to_string(ext_dir.join("multifile_b.ssa")).expect("read multifile_b");

        let mut session = CompileSession::new(TargetKind::Arm64, CompileOptions::default());
        assert_eq!(session.state(), SessionState::Initialized);

        let mod_a = session
            .parse_unit(&src_a, "multifile_a.ssa")
            .expect("parse multifile_a");
        let mut out = Vec::new();
        session
            .compile_unit(mod_a, &mut out)
            .expect("compile multifile_a");
        assert_eq!(session.state(), SessionState::UnitReady);

        let mod_b = session
            .parse_unit(&src_b, "multifile_b.ssa")
            .expect("parse multifile_b");
        session
            .compile_unit(mod_b, &mut out)
            .expect("compile multifile_b");
        assert_eq!(session.state(), SessionState::UnitReady);

        session.finish(&mut out).expect("finish multifile session");

        let asm = String::from_utf8(out).expect("valid utf-8 assembly");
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

        // Verify file-scoped Module.types reset across units with reused type name `:pair`.
        let unit1_src = concat!(
            "type :pair = { w, w }\n",
            "export function w $first_w(:pair %p) {\n",
            "@start\n",
            "\t%v =w loadw %p\n",
            "\tret %v\n",
            "}\n",
        );
        let unit2_src = concat!(
            "type :pair = { d, d }\n",
            "export function d $first_d(:pair %p) {\n",
            "@start\n",
            "\t%v =d loadd %p\n",
            "\tret %v\n",
            "}\n",
        );
        let mut type_session = CompileSession::new(TargetKind::Arm64, CompileOptions::default());
        let m1 = type_session
            .parse_unit(unit1_src, "u1.ssa")
            .expect("parse u1 with w pair");
        assert_eq!(m1.types.len(), 1);
        assert_eq!(m1.types[qbe_ir::TypId(0)].size, 8);
        let mut type_out = Vec::new();
        type_session
            .compile_unit(m1, &mut type_out)
            .expect("compile u1");

        let m2 = type_session
            .parse_unit(unit2_src, "u2.ssa")
            .expect("parse u2 with redefined d pair");
        assert_eq!(m2.types.len(), 1);
        assert_eq!(m2.types[qbe_ir::TypId(0)].size, 16);
        type_session
            .compile_unit(m2, &mut type_out)
            .expect("compile u2");
        type_session
            .finish(&mut type_out)
            .expect("finish type_session");
    }

    #[test]
    fn session_failed_state_guard() {
        let mut session = CompileSession::new(TargetKind::Arm64, CompileOptions::default());
        assert_eq!(session.state(), SessionState::Initialized);

        let parse_err = session
            .parse_unit("function $empty() {\n}\n", "empty.ssa")
            .unwrap_err();
        match parse_err {
            CompileError::Parse {
                filename,
                line,
                kind,
                ..
            } => {
                assert_eq!(filename, "empty.ssa");
                assert_eq!(line, 2);
                assert_eq!(kind, ParseErrorKind::EmptyFunction);
            }
            other => panic!("expected Parse EmptyFunction, got {other:?}"),
        }
        assert_eq!(session.state(), SessionState::Failed);

        let valid_src = "export function w $ok() {\n@start\n\tret 7\n}\n";
        let err_parse_after_fail = session.parse_unit(valid_src, "ok.ssa").unwrap_err();
        match err_parse_after_fail {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "CompileSession");
                assert_eq!(
                    message,
                    "session is in Failed state; cannot parse further units"
                );
            }
            other => panic!("expected InvalidInput from parse_unit, got {other:?}"),
        }

        let mut clean_session = CompileSession::new(TargetKind::Arm64, CompileOptions::default());
        let valid_mod = clean_session
            .parse_unit(valid_src, "ok.ssa")
            .expect("parse valid module in clean session");

        let mut out = Vec::new();
        let err_compile_after_fail = session.compile_unit(valid_mod, &mut out).unwrap_err();
        match err_compile_after_fail {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "CompileSession");
                assert_eq!(
                    message,
                    "session is in Failed state; cannot compile further units"
                );
            }
            other => panic!("expected InvalidInput from compile_unit, got {other:?}"),
        }
        assert_eq!(out, Vec::<u8>::new());

        let err_finish_after_fail = session.finish(&mut out).unwrap_err();
        match err_finish_after_fail {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "CompileSession");
                assert_eq!(message, "session is in Failed state; cannot finish");
            }
            other => panic!("expected InvalidInput from finish, got {other:?}"),
        }
        assert_eq!(out, Vec::<u8>::new());

        // Also verify compile_unit error transitions to Failed and guards finish().
        let mut compile_fail_session =
            CompileSession::new(TargetKind::Arm64, CompileOptions::default());
        let bad_common = compile_fail_session
            .parse_unit("common data $bad = { w 1 }\n", "bad_common.ssa")
            .expect("parse common data");
        let mut out2 = Vec::new();
        let err_dat = compile_fail_session
            .compile_unit(bad_common, &mut out2)
            .unwrap_err();
        match err_dat {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "emit_dat");
                assert_eq!(message, "invalid common data definition 'bad'");
            }
            other => panic!("expected InvalidInput from emit_dat, got {other:?}"),
        }
        assert_eq!(compile_fail_session.state(), SessionState::Failed);
        assert_eq!(out2, Vec::<u8>::new());

        let err_fin2 = compile_fail_session.finish(&mut out2).unwrap_err();
        match err_fin2 {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "CompileSession");
                assert_eq!(message, "session is in Failed state; cannot finish");
            }
            other => panic!("expected InvalidInput from finish, got {other:?}"),
        }
        assert_eq!(out2, Vec::<u8>::new());
    }

    #[test]
    fn debug_flags_suppress_dbgfile_and_asm() {
        let ext_dir = workspace_root().join("tests/extensions");
        let src = fs::read_to_string(ext_dir.join("dbg_file_loc.ssa")).expect("read dbg_file_loc");

        let dbg_buf = SharedBuf::default();
        let opts = CompileOptions {
            debug_flags: DebugFlags::parse("P"),
            debug_writer: Some(Box::new(dbg_buf.clone())),
        };
        let mut asm_out = Vec::new();
        compile_source(
            &src,
            "dbg_file_loc.ssa",
            TargetKind::Arm64,
            opts,
            &mut asm_out,
        )
        .expect("compile with -dP succeeds");

        assert_eq!(asm_out, Vec::<u8>::new());
        let expected_dbg = concat!(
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
            "}\n\n",
        );
        assert_eq!(dbg_buf.snapshot(), expected_dbg);

        // Also verify `Data` + `DbgFile` + `Func` + `emit_fin` all emit zero bytes under `-dP`.
        let combined_src = concat!(
            "dbgfile \"combined.c\"\n",
            "export data $g = { w 42 }\n",
            "export function w $one() {\n",
            "@start\n",
            "\tret 1\n",
            "}\n",
        );
        let dbg_buf2 = SharedBuf::default();
        let opts2 = CompileOptions {
            debug_flags: DebugFlags::parse("P"),
            debug_writer: Some(Box::new(dbg_buf2.clone())),
        };
        let mut asm_out2 = Vec::new();
        compile_source(
            combined_src,
            "combined.ssa",
            TargetKind::Arm64,
            opts2,
            &mut asm_out2,
        )
        .expect("compile combined with -dP succeeds");
        assert_eq!(asm_out2, Vec::<u8>::new());
        assert_eq!(
            dbg_buf2.snapshot(),
            concat!(
                "**** Function one ****\n",
                "> After parsing:\n",
                "function $one() {\n",
                "@start\n",
                "\tretw 1\n",
                "}\n\n",
            )
        );
    }

    #[test]
    fn pipeline_missing_start_block_ifconvert_gating_and_isel_debug_sink() {
        let mut empty_fn = Fn::new("no_blocks", Lnk::default());
        let types = IndexVec::new();
        let mut emit_ctx = qbe_ir::EmitContext::new(TargetKind::Arm64);
        let target = Target::from(TargetKind::Arm64);
        let err =
            run_function_pipeline(&mut empty_fn, &types, &target, &mut emit_ctx, None).unwrap_err();
        match err {
            CompileError::Internal { pass, message } => {
                assert_eq!(pass, "pipeline");
                assert_eq!(
                    message,
                    "function 'no_blocks' start block BlkId(0) is missing (blks len 0)"
                );
            }
            other => panic!("expected Internal missing start block error, got {other:?}"),
        }

        // Verify `-dK` runs `ifconvert` on `amd64_sysv` (`can_sel() == true`) and skips it on `arm64`.
        let diamond_src = concat!(
            "export function w $pick(w %c, w %a, w %b) {\n",
            "@start\n",
            "\tjnz %c, @t, @f\n",
            "@t\n",
            "\tjmp @j\n",
            "@f\n",
            "\tjmp @j\n",
            "@j\n",
            "\t%r =w phi @t %a, @f %b\n",
            "\tret %r\n",
            "}\n",
        );
        let amd64_k = SharedBuf::default();
        let mut asm_k_amd64 = Vec::new();
        compile_source(
            diamond_src,
            "pick.ssa",
            TargetKind::Amd64Sysv,
            CompileOptions {
                debug_flags: DebugFlags::parse("K"),
                debug_writer: Some(Box::new(amd64_k.clone())),
            },
            &mut asm_k_amd64,
        )
        .expect("compile pick on amd64_sysv with -dK");
        assert_eq!(asm_k_amd64, Vec::<u8>::new());
        assert_eq!(
            amd64_k.snapshot(),
            concat!(
                "**** Function pick ****\n",
                "> If-conversion:\n",
                "    @start -> @t, @f -> @j\n",
                "\n> After if-conversion:\n",
                "function $pick() {\n",
                "@start\n",
                "\t%c =w par\n",
                "\t%a =w par\n",
                "\t%b =w par\n",
                "\tsel0 %c\n",
                "\t%r =w sel1 %a, %b\n",
                "\tjmp @j\n",
                "@f\n",
                "\tjmp @j\n",
                "@t\n",
                "@j\n",
                "\tretw %r\n",
                "}\n\n",
            )
        );

        let arm64_k = SharedBuf::default();
        let mut asm_k_arm64 = Vec::new();
        compile_source(
            diamond_src,
            "pick.ssa",
            TargetKind::Arm64,
            CompileOptions {
                debug_flags: DebugFlags::parse("K"),
                debug_writer: Some(Box::new(arm64_k.clone())),
            },
            &mut asm_k_arm64,
        )
        .expect("compile pick on arm64 with -dK");
        assert_eq!(asm_k_arm64, Vec::<u8>::new());
        assert_eq!(arm64_k.snapshot(), "**** Function pick ****\n");

        // Verify `-dI` with FP constant on `amd64_sysv` mutates `emit_ctx.interner` cleanly via `DebugSink`.
        let fp_src = concat!(
            "export function d $add_fp(d %x) {\n",
            "@start\n",
            "\t%r =d add %x, d_1.5\n",
            "\tret %r\n",
            "}\n",
        );
        let dbg_buf = SharedBuf::default();
        let opts = CompileOptions {
            debug_flags: DebugFlags::parse("I"),
            debug_writer: Some(Box::new(dbg_buf.clone())),
        };
        let mut asm_out = Vec::new();
        compile_source(
            fp_src,
            "add_fp.ssa",
            TargetKind::Amd64Sysv,
            opts,
            &mut asm_out,
        )
        .expect("compile amd64_sysv with -dI");
        assert_eq!(asm_out, Vec::<u8>::new());
        assert_eq!(
            dbg_buf.snapshot(),
            concat!(
                "**** Function add_fp ****\n",
                "> After instruction selection:\n",
                "function $add_fp() {\n",
                "@start\n",
                "\t%x =d copy R17\n",
                "\t%r =d add %x, [$\".Lfp0\"]\n",
                "\tR17 =d copy %r\n",
                "\tret0 0004\n",
                "}\n\n",
            )
        );
    }
}
