//! ARM64 (`arm64` ELF and `arm64_apple` Mach-O) backend.

pub mod abi;
pub mod emit;
pub mod isel;
pub mod reg;

use std::io::Write;

use qbe_ir::{
    CfgInfo, CompileError, DebugCtx, DebugSink, EmitContext, Fn, IndexVec, LoopInfo, Op, Ref,
    RegInfo, TargetKind, TargetSpec, Typ, TypId, UseInfo,
};

use crate::arm64::abi::{apple_extsb, arm64_abi, arm64_argregs, arm64_retregs};
use crate::arm64::emit::arm64_emit_fn;
use crate::arm64::isel::arm64_isel;
use crate::arm64::reg::ARM64_REG_INFO;
use crate::backend::TargetBackend;

/// AArch64 ELF backend (`arm64`).
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, Default)]
pub struct Arm64Elf;

/// AArch64 Apple Mach-O backend (`arm64_apple`).
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, Default)]
pub struct Arm64Apple;

impl TargetSpec for Arm64Elf {
    fn kind(&self) -> TargetKind {
        TargetKind::Arm64
    }

    fn name(&self) -> &'static str {
        "arm64"
    }

    fn reg_info(&self) -> RegInfo {
        ARM64_REG_INFO
    }

    fn ret_regs(&self, call_ref: Ref) -> (u64, [u8; 2]) {
        arm64_retregs(call_ref)
    }

    fn arg_regs(&self, call_ref: Ref) -> (u64, [u8; 2]) {
        arm64_argregs(call_ref)
    }

    fn mem_args(&self, _op: Op) -> u8 {
        0
    }

    fn can_sel(&self) -> bool {
        false
    }

    fn is_apple(&self) -> bool {
        false
    }

    fn is_windows(&self) -> bool {
        false
    }

    fn as_loc(&self) -> &'static str {
        ".L"
    }

    fn as_sym(&self) -> &'static str {
        ""
    }
}

impl TargetBackend for Arm64Elf {
    fn abi0(&self, fn_: &mut Fn, _dbg: Option<&mut DebugCtx<'_>>) -> Result<(), CompileError> {
        qbe_opt::elimsb(fn_);
        Ok(())
    }

    fn abi1(
        &self,
        fn_: &mut Fn,
        types: &IndexVec<TypId, Typ>,
        loop_info: Option<&mut LoopInfo>,
        dbg: Option<&mut DebugCtx<'_>>,
    ) -> Result<(), CompileError> {
        arm64_abi(fn_, types, false, loop_info, dbg)
    }

    fn isel(
        &self,
        fn_: &mut Fn,
        use_info: &mut UseInfo,
        emit_ctx: &mut EmitContext,
        dbg: Option<&mut DebugSink<'_>>,
    ) -> Result<(), CompileError> {
        arm64_isel(fn_, use_info, emit_ctx, false, dbg)
    }

    fn emit_fn(
        &self,
        fn_: &Fn,
        cfg: &CfgInfo,
        emit_ctx: &mut EmitContext,
        out: &mut dyn Write,
    ) -> Result<(), CompileError> {
        arm64_emit_fn(fn_, cfg, emit_ctx, false, self.as_loc(), self.as_sym(), out)
    }

    fn emit_fin(
        &self,
        emit_ctx: &mut EmitContext,
        out: &mut dyn Write,
    ) -> Result<(), CompileError> {
        emit_ctx.elf_emit_fin(out)?;
        Ok(())
    }
}

impl TargetSpec for Arm64Apple {
    fn kind(&self) -> TargetKind {
        TargetKind::Arm64Apple
    }

    fn name(&self) -> &'static str {
        "arm64_apple"
    }

    fn reg_info(&self) -> RegInfo {
        ARM64_REG_INFO
    }

    fn ret_regs(&self, call_ref: Ref) -> (u64, [u8; 2]) {
        arm64_retregs(call_ref)
    }

    fn arg_regs(&self, call_ref: Ref) -> (u64, [u8; 2]) {
        arm64_argregs(call_ref)
    }

    fn mem_args(&self, _op: Op) -> u8 {
        0
    }

    fn can_sel(&self) -> bool {
        false
    }

    fn is_apple(&self) -> bool {
        true
    }

    fn is_windows(&self) -> bool {
        false
    }

    fn as_loc(&self) -> &'static str {
        "L"
    }

    fn as_sym(&self) -> &'static str {
        "_"
    }
}

impl TargetBackend for Arm64Apple {
    fn abi0(&self, fn_: &mut Fn, dbg: Option<&mut DebugCtx<'_>>) -> Result<(), CompileError> {
        apple_extsb(fn_, dbg)
    }

    fn abi1(
        &self,
        fn_: &mut Fn,
        types: &IndexVec<TypId, Typ>,
        loop_info: Option<&mut LoopInfo>,
        dbg: Option<&mut DebugCtx<'_>>,
    ) -> Result<(), CompileError> {
        arm64_abi(fn_, types, true, loop_info, dbg)
    }

    fn isel(
        &self,
        fn_: &mut Fn,
        use_info: &mut UseInfo,
        emit_ctx: &mut EmitContext,
        dbg: Option<&mut DebugSink<'_>>,
    ) -> Result<(), CompileError> {
        arm64_isel(fn_, use_info, emit_ctx, true, dbg)
    }

    fn emit_fn(
        &self,
        fn_: &Fn,
        cfg: &CfgInfo,
        emit_ctx: &mut EmitContext,
        out: &mut dyn Write,
    ) -> Result<(), CompileError> {
        arm64_emit_fn(fn_, cfg, emit_ctx, true, self.as_loc(), self.as_sym(), out)
    }

    fn emit_fin(
        &self,
        emit_ctx: &mut EmitContext,
        out: &mut dyn Write,
    ) -> Result<(), CompileError> {
        emit_ctx.macho_emit_fin(out)?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use std::io::Write;
    use std::process::{Command, Stdio};

    use qbe_ir::{
        Align, Blk, Cls, CompileError, Con, DebugCtx, DebugFlags, EmitContext, FieldKind, Fn,
        IndexVec, Ins, Jmp, JmpKind, Lnk, MAX_ALLOC_BYTES, Op, Ref, Sym, SymKind, TargetKind,
        TargetSpec, TmpId, Typ, ValCls, print_fn,
    };
    use qbe_opt::{fillcfg, fillcost, filllive, fillloop, filluse, rega, simpl, simpljmp, spill};
    use tempfile::tempdir;

    use crate::arm64::abi::{CPTR, Class, typclass};
    use crate::arm64::reg::{
        ARM64_RCLOB, ARM64_REG_INFO, ARM64_RSAVE, FP, IP0, IP1, LR, NFPR, NFPS, NGPR, NGPS, NRGLOB,
        R0, R1, R2, R8, R9, R18, RGLOB, SP, V0, V1, V2, V3, V30, arm64_logimm,
    };
    use crate::{Arm64Apple, Arm64Elf, Target, TargetBackend};

    fn make_fn(name: &str, target: &impl TargetSpec) -> Fn {
        let mut fn_ = Fn::new(name, Lnk::default());
        fn_.bind_target_regs(target.reg_info());
        fn_
    }

    fn run_clang_assemble(target_triple: &str, asm: &str) -> Vec<u8> {
        let clang = std::env::var("QBE_CLANG").unwrap_or_else(|_| "clang".into());
        let dir = tempdir().expect("create temp dir");
        let obj_path = dir.path().join("out.o");
        let mut child = Command::new(&clang)
            .args(["-target", target_triple, "-c", "-x", "assembler", "-", "-o"])
            .arg(&obj_path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap_or_else(|e| panic!("failed to spawn {clang}: {e}"));
        child
            .stdin
            .as_mut()
            .expect("stdin piped")
            .write_all(asm.as_bytes())
            .expect("write asm to clang stdin");
        let output = child.wait_with_output().expect("wait for clang");
        assert_eq!(
            output.status.code(),
            Some(0),
            "clang failed for {target_triple}:\nstderr: {}\nasm:\n{asm}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&output.stderr),
            "",
            "unexpected clang warnings for {target_triple}"
        );
        std::fs::read(&obj_path).expect("read assembled object file")
    }

    #[test]
    fn arm64_hfa_rle_classification() {
        let types: IndexVec<qbe_ir::TypId, Typ> = IndexVec::new();

        let ddd = Typ::compute_layout(
            "ddd".into(),
            false,
            None,
            &[vec![
                (FieldKind::Double, 1),
                (FieldKind::Double, 1),
                (FieldKind::Double, 1),
            ]],
            &types,
            "test.ssa",
            1,
            0..1,
        )
        .unwrap();
        assert_eq!(ddd.size, 24);
        assert_eq!(
            typclass(&ddd, &types, 0, 0).unwrap(),
            Class {
                class: 0,
                ishfa: true,
                hfa_base: Cls::Kd,
                hfa_size: 3,
                size: 24,
                align: 8,
                ty_size: 24,
                ty_align: Align::ALIGN8,
                nreg: 3,
                ngp: 0,
                nfp: 3,
                reg: [V0, V1, V2, 0],
                cls: [ValCls::Kd, ValCls::Kd, ValCls::Kd, ValCls::Kw],
            }
        );

        let d4 = Typ::compute_layout(
            "d4".into(),
            false,
            None,
            &[vec![(FieldKind::Double, 4)]],
            &types,
            "test.ssa",
            2,
            0..1,
        )
        .unwrap();
        assert_eq!(d4.size, 32);
        assert_eq!(
            typclass(&d4, &types, 0, 0).unwrap(),
            Class {
                class: 0,
                ishfa: true,
                hfa_base: Cls::Kd,
                hfa_size: 4,
                size: 32,
                align: 8,
                ty_size: 32,
                ty_align: Align::ALIGN8,
                nreg: 4,
                ngp: 0,
                nfp: 4,
                reg: [V0, V1, V2, V3],
                cls: [ValCls::Kd, ValCls::Kd, ValCls::Kd, ValCls::Kd],
            }
        );

        let huge_buf = Typ::compute_layout(
            "buf".into(),
            false,
            None,
            &[vec![(FieldKind::Byte, 1_073_741_824)]],
            &types,
            "test.ssa",
            3,
            0..1,
        )
        .unwrap();
        assert_eq!(
            typclass(&huge_buf, &types, 0, 0).unwrap(),
            Class {
                class: CPTR,
                ishfa: false,
                hfa_base: Cls::Kx,
                hfa_size: 0,
                size: 8,
                align: 8,
                ty_size: 1_073_741_824,
                ty_align: Align::BYTE,
                nreg: 0,
                ngp: 1,
                nfp: 0,
                reg: [R0, 0, 0, 0],
                cls: [ValCls::Kl, ValCls::Kw, ValCls::Kw, ValCls::Kw],
            }
        );

        let empty_non_dark = Typ::compute_layout(
            "empty".into(),
            false,
            None,
            &[vec![]],
            &types,
            "test.ssa",
            4,
            0..1,
        )
        .unwrap();
        assert_eq!(
            typclass(&empty_non_dark, &types, 0, 0).unwrap(),
            Class {
                class: 0,
                ishfa: true,
                hfa_base: Cls::Kx,
                hfa_size: 0,
                size: 0,
                align: 8,
                ty_size: 0,
                ty_align: Align::BYTE,
                nreg: 0,
                ngp: 0,
                nfp: 0,
                reg: [0, 0, 0, 0],
                cls: [ValCls::Kw, ValCls::Kw, ValCls::Kw, ValCls::Kw],
            }
        );

        let empty_dark = Typ::dark("empty_dark".into(), Align::BYTE, 0);
        assert_eq!(
            typclass(&empty_dark, &types, 0, 0).unwrap(),
            Class {
                class: CPTR,
                ishfa: false,
                hfa_base: Cls::Kx,
                hfa_size: 0,
                size: 8,
                align: 8,
                ty_size: 0,
                ty_align: Align::BYTE,
                nreg: 0,
                ngp: 1,
                nfp: 0,
                reg: [R0, 0, 0, 0],
                cls: [ValCls::Kl, ValCls::Kw, ValCls::Kw, ValCls::Kw],
            }
        );

        let overaligned = Typ::dark("align16".into(), Align::ALIGN16, 16);
        let err = typclass(&overaligned, &types, 0, 0).unwrap_err();
        match err {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "arm64_abi");
                assert_eq!(message, "alignments larger than 8 are not supported");
            }
            other => panic!("expected InvalidInput, got {other:?}"),
        }

        let mix_union = Typ::compute_layout(
            "mix_u".into(),
            true,
            None,
            &[vec![(FieldKind::Single, 1)], vec![(FieldKind::Double, 1)]],
            &types,
            "test.ssa",
            5,
            0..1,
        )
        .unwrap();
        assert_eq!(
            typclass(&mix_union, &types, 0, 0).unwrap(),
            Class {
                class: 0,
                ishfa: false,
                hfa_base: Cls::Kx,
                hfa_size: 0,
                size: 8,
                align: 8,
                ty_size: 8,
                ty_align: Align::ALIGN8,
                nreg: 1,
                ngp: 1,
                nfp: 0,
                reg: [R0, 0, 0, 0],
                cls: [ValCls::Kl, ValCls::Kw, ValCls::Kw, ValCls::Kw],
            }
        );

        let five_floats = Typ::compute_layout(
            "s5".into(),
            false,
            None,
            &[vec![(FieldKind::Single, 5)]],
            &types,
            "test.ssa",
            6,
            0..1,
        )
        .unwrap();
        assert_eq!(
            typclass(&five_floats, &types, 0, 0).unwrap(),
            Class {
                class: CPTR,
                ishfa: false,
                hfa_base: Cls::Kx,
                hfa_size: 0,
                size: 8,
                align: 8,
                ty_size: 20,
                ty_align: Align::ALIGN4,
                nreg: 0,
                ngp: 1,
                nfp: 0,
                reg: [R0, 0, 0, 0],
                cls: [ValCls::Kl, ValCls::Kw, ValCls::Kw, ValCls::Kw],
            }
        );

        let gpr_pair = Typ::compute_layout(
            "wl".into(),
            false,
            None,
            &[vec![(FieldKind::Word, 1), (FieldKind::Long, 1)]],
            &types,
            "test.ssa",
            7,
            0..1,
        )
        .unwrap();
        assert_eq!(
            typclass(&gpr_pair, &types, 0, 0).unwrap(),
            Class {
                class: 0,
                ishfa: false,
                hfa_base: Cls::Kx,
                hfa_size: 0,
                size: 16,
                align: 8,
                ty_size: 16,
                ty_align: Align::ALIGN8,
                nreg: 2,
                ngp: 2,
                nfp: 0,
                reg: [R0, R1, 0, 0],
                cls: [ValCls::Kl, ValCls::Kl, ValCls::Kw, ValCls::Kw],
            }
        );
    }

    #[test]
    fn arm64_apple_abi0_extsb_and_align4() {
        let mut emit_ctx = EmitContext::new(TargetKind::Arm64Apple);
        let callee_sym = emit_ctx.interner.intern("callee");

        let mut fn_apple = make_fn("ext_test", &Arm64Apple);
        fn_apple.lnk.export = true;
        fn_apple.lnk.align = Some(Align::ALIGN16);
        let b0 = fn_apple.blks.push(Blk::new("start"));
        fn_apple.start = b0;

        let p0 = Ref::Tmp(fn_apple.new_tmp(Some("p"), Cls::Kw));
        let p1 = Ref::Tmp(fn_apple.new_tmp(Some("q"), Cls::Kw));
        let res = Ref::Tmp(fn_apple.new_tmp(Some("r"), Cls::Kw));
        let callee = Ref::Con(fn_apple.new_con(Con::addr(
            Sym {
                kind: SymKind::Glo,
                id: callee_sym,
            },
            0,
        )));

        fn_apple.blks[b0].ins = vec![
            Ins::new(Op::Parsb, ValCls::Kw, p0, Ref::None, Ref::None),
            Ins::new(Op::Paruh, ValCls::Kw, p1, Ref::None, Ref::None),
            Ins::new(Op::Argsb, ValCls::Kw, Ref::None, p0, Ref::None),
            Ins::new(Op::Arguh, ValCls::Kw, Ref::None, p1, Ref::None),
            Ins::new(Op::Call, ValCls::Kw, res, callee, Ref::None),
        ];
        fn_apple.blks[b0].jmp = Jmp::new(JmpKind::Retsh, res);

        let mut fn_elf = fn_apple.clone();

        let mut dbg_out = Vec::new();
        {
            let mut dbg = DebugCtx {
                flags: DebugFlags::A,
                interner: &emit_ctx.interner,
                out: &mut dbg_out,
            };
            Arm64Apple.abi0(&mut fn_apple, Some(&mut dbg)).unwrap();
        }

        let t_ret = Ref::Tmp(TmpId(67));
        let t_arg1 = Ref::Tmp(TmpId(68));
        let t_arg0 = Ref::Tmp(TmpId(69));
        assert_eq!(
            fn_apple.blks[b0].ins,
            vec![
                Ins::new(Op::Parsb, ValCls::Kw, p0, Ref::None, Ref::None),
                Ins::new(Op::Paruh, ValCls::Kw, p1, Ref::None, Ref::None),
                Ins::new(Op::Extsb, ValCls::Kw, t_arg0, p0, Ref::None),
                Ins::new(Op::Extuh, ValCls::Kw, t_arg1, p1, Ref::None),
                Ins::new(Op::Argsb, ValCls::Kw, Ref::None, t_arg0, Ref::None),
                Ins::new(Op::Arguh, ValCls::Kw, Ref::None, t_arg1, Ref::None),
                Ins::new(Op::Call, ValCls::Kw, res, callee, Ref::None),
                Ins::new(Op::Extsh, ValCls::Kw, t_ret, res, Ref::None),
            ]
        );
        assert_eq!(fn_apple.blks[b0].jmp, Jmp::new(JmpKind::Retw, t_ret));

        let mut expected_dbg = Vec::new();
        writeln!(&mut expected_dbg, "\n> After Apple pre-ABI:").unwrap();
        print_fn(&fn_apple, &emit_ctx.interner, &mut expected_dbg).unwrap();
        assert_eq!(
            String::from_utf8(dbg_out).unwrap(),
            String::from_utf8(expected_dbg).unwrap()
        );

        Arm64Elf.abi0(&mut fn_elf, None).unwrap();
        assert_eq!(
            fn_elf.blks[b0].ins,
            vec![
                Ins::new(Op::Par, ValCls::Kw, p0, Ref::None, Ref::None),
                Ins::new(Op::Par, ValCls::Kw, p1, Ref::None, Ref::None),
                Ins::new(Op::Arg, ValCls::Kw, Ref::None, p0, Ref::None),
                Ins::new(Op::Arg, ValCls::Kw, Ref::None, p1, Ref::None),
                Ins::new(Op::Call, ValCls::Kw, res, callee, Ref::None),
            ]
        );
        assert_eq!(fn_elf.blks[b0].jmp, Jmp::new(JmpKind::Retw, res));

        let mut fn_emit = make_fn("align_fn", &Arm64Apple);
        fn_emit.lnk.export = true;
        fn_emit.lnk.align = Some(Align::ALIGN16);
        let eb0 = fn_emit.blks.push(Blk::new("start"));
        fn_emit.start = eb0;
        fn_emit.blks[eb0].jmp = Jmp::new(JmpKind::Ret0, Ref::Call(0));
        let cfg = fillcfg(&mut fn_emit, None);

        let mut asm = Vec::new();
        Arm64Apple
            .emit_fn(&fn_emit, &cfg, &mut emit_ctx, &mut asm)
            .unwrap();
        assert_eq!(fn_emit.lnk.align, Some(Align::ALIGN16));
        assert_eq!(emit_ctx.bb_id_base, 1);
        assert_eq!(
            String::from_utf8(asm).unwrap(),
            concat!(
                ".text\n",
                ".balign 4\n",
                ".globl _align_fn\n",
                "_align_fn:\n",
                "\thint\t#34\n",
                "\tstp\tx29, x30, [sp, -16]!\n",
                "\tmov\tx29, sp\n",
                "\tldp\tx29, x30, [sp], 16\n",
                "\tret\n",
            )
        );
    }

    #[test]
    fn arm64_elf_vs_apple_tls_and_ext() {
        fn compile_sym_addr<T: TargetBackend>(
            target: &T,
            fn_name: &str,
            sym_name: &str,
            kind: SymKind,
        ) -> String {
            let mut emit_ctx = EmitContext::new(target.kind());
            let sym_id = emit_ctx.interner.intern(sym_name);
            let mut fn_ = make_fn(fn_name, target);
            fn_.lnk.export = true;
            let b0 = fn_.blks.push(Blk::new("start"));
            fn_.start = b0;
            let t_addr = Ref::Tmp(fn_.new_tmp(Some("addr"), Cls::Kl));
            let c_addr = Ref::Con(fn_.new_con(Con::addr(Sym { kind, id: sym_id }, 0)));
            fn_.blks[b0].ins = vec![Ins::new(Op::Copy, ValCls::Kl, t_addr, c_addr, Ref::None)];
            fn_.blks[b0].jmp = Jmp::new(JmpKind::Retl, t_addr);

            let types: IndexVec<qbe_ir::TypId, Typ> = IndexVec::new();
            target.abi0(&mut fn_, None).unwrap();
            let cfg = fillcfg(&mut fn_, None);
            let _ = filluse(&mut fn_, &cfg);
            target.abi1(&mut fn_, &types, None, None).unwrap();
            simpl(&mut fn_);
            let cfg = fillcfg(&mut fn_, None);
            let mut uses = filluse(&mut fn_, &cfg);
            target
                .isel(&mut fn_, &mut uses, &mut emit_ctx, None)
                .unwrap();
            let cfg = fillcfg(&mut fn_, None);
            let mut live = filllive(&fn_, &cfg, target, None);
            let mut loops = fillloop(&fn_, &cfg);
            fillcost(&mut fn_, &cfg, &loops, &mut live, None);
            let reg_live = spill(&mut fn_, &cfg, live, &loops, target, None).unwrap();
            rega(&mut fn_, &cfg, &mut loops, reg_live, target, None).unwrap();
            let cfg = fillcfg(&mut fn_, Some(&loops));
            simpljmp(&mut fn_, &cfg, &mut loops);
            let cfg = fillcfg(&mut fn_, Some(&loops));

            let mut asm = Vec::new();
            target.emit_fn(&fn_, &cfg, &mut emit_ctx, &mut asm).unwrap();
            String::from_utf8(asm).unwrap()
        }

        let mut elf_ctx = EmitContext::new(TargetKind::Arm64);
        let tls_sym = elf_ctx.interner.intern("ext_tls_var");
        let mut fn_elf = make_fn("bad_tls", &Arm64Elf);
        let b0 = fn_elf.blks.push(Blk::new("start"));
        fn_elf.start = b0;
        let c_tls = Ref::Con(fn_elf.new_con(Con::addr(
            Sym {
                kind: SymKind::ExtThr,
                id: tls_sym,
            },
            0,
        )));
        fn_elf.blks[b0].ins = vec![Ins::new(
            Op::Copy,
            ValCls::Kl,
            Ref::Tmp(TmpId(u32::from(R0))),
            c_tls,
            Ref::None,
        )];
        fn_elf.blks[b0].jmp = Jmp::new(JmpKind::Ret0, Ref::Call(1));
        let cfg_elf = fillcfg(&mut fn_elf, None);
        let mut out_elf = Vec::new();
        let err = Arm64Elf
            .emit_fn(&fn_elf, &cfg_elf, &mut elf_ctx, &mut out_elf)
            .unwrap_err();
        match err {
            CompileError::UnsupportedTargetFeature { target, feature } => {
                assert_eq!(target, "arm64");
                assert_eq!(feature, "extern thread unavailable on arm64");
            }
            other => panic!("expected UnsupportedTargetFeature, got {other:?}"),
        }

        assert_eq!(
            compile_sym_addr(&Arm64Apple, "good_tls", "ext_tls_var", SymKind::ExtThr),
            concat!(
                ".text\n",
                ".balign 4\n",
                ".globl _good_tls\n",
                "_good_tls:\n",
                "\thint\t#34\n",
                "\tstp\tx29, x30, [sp, -16]!\n",
                "\tmov\tx29, sp\n",
                "\tadrp\tx0, _ext_tls_var@tlvppage\n",
                "\tldr\tx0, [x0, _ext_tls_var@tlvppageoff]\n",
                "\tldr\tx1, [x0]\n",
                "\tblr\tx1\n",
                "\tldp\tx29, x30, [sp], 16\n",
                "\tret\n",
            )
        );

        assert_eq!(
            compile_sym_addr(&Arm64Elf, "ext_addr", "ext_var", SymKind::Ext),
            concat!(
                ".text\n",
                ".globl ext_addr\n",
                "ext_addr:\n",
                "\thint\t#34\n",
                "\tstp\tx29, x30, [sp, -16]!\n",
                "\tmov\tx29, sp\n",
                "\tadrp\tx0, :got:ext_var\n",
                "\tldr\tx0, [x0, #:got_lo12:ext_var]\n",
                "\tldp\tx29, x30, [sp], 16\n",
                "\tret\n",
                ".type ext_addr, @function\n",
                ".size ext_addr, .-ext_addr\n",
            )
        );

        assert_eq!(
            compile_sym_addr(&Arm64Apple, "ext_addr", "ext_var", SymKind::Ext),
            concat!(
                ".text\n",
                ".balign 4\n",
                ".globl _ext_addr\n",
                "_ext_addr:\n",
                "\thint\t#34\n",
                "\tstp\tx29, x30, [sp, -16]!\n",
                "\tmov\tx29, sp\n",
                "\tadrp\tx0, _ext_var@gotpage\n",
                "\tldr\tx0, [x0, _ext_var@gotpageoff]\n",
                "\tldp\tx29, x30, [sp], 16\n",
                "\tret\n",
            )
        );

        assert_eq!(
            compile_sym_addr(&Arm64Elf, "local_tls", "local_tls_var", SymKind::Thr),
            concat!(
                ".text\n",
                ".globl local_tls\n",
                "local_tls:\n",
                "\thint\t#34\n",
                "\tstp\tx29, x30, [sp, -16]!\n",
                "\tmov\tx29, sp\n",
                "\tmrs\tx0, tpidr_el0\n",
                "\tadd\tx0, x0, #:tprel_hi12:local_tls_var, lsl #12\n",
                "\tadd\tx0, x0, #:tprel_lo12_nc:local_tls_var\n",
                "\tldp\tx29, x30, [sp], 16\n",
                "\tret\n",
                ".type local_tls, @function\n",
                ".size local_tls, .-local_tls\n",
            )
        );

        assert_eq!(
            compile_sym_addr(&Arm64Apple, "local_tls", "local_tls_var", SymKind::Thr),
            concat!(
                ".text\n",
                ".balign 4\n",
                ".globl _local_tls\n",
                "_local_tls:\n",
                "\thint\t#34\n",
                "\tstp\tx29, x30, [sp, -16]!\n",
                "\tmov\tx29, sp\n",
                "\tadrp\tx0, _local_tls_var@tlvppage\n",
                "\tldr\tx0, [x0, _local_tls_var@tlvppageoff]\n",
                "\tldr\tx1, [x0]\n",
                "\tblr\tx1\n",
                "\tldp\tx29, x30, [sp], 16\n",
                "\tret\n",
            )
        );

        let mut fn_r18_apple = make_fn("avoid_r18", &Arm64Apple);
        fn_r18_apple.slot = 10_000;
        let rb0 = fn_r18_apple.blks.push(Blk::new("start"));
        fn_r18_apple.start = rb0;
        fn_r18_apple.blks[rb0].ins = vec![Ins::new(
            Op::Storel,
            ValCls::Kw,
            Ref::None,
            Ref::Tmp(TmpId(u32::from(IP1))),
            Ref::Slot(9_000),
        )];
        fn_r18_apple.blks[rb0].jmp = Jmp::new(JmpKind::Ret0, Ref::Call(0));
        let cfg_r18_apple = fillcfg(&mut fn_r18_apple, None);
        let mut r18_apple_ctx = EmitContext::new(TargetKind::Arm64Apple);
        let mut r18_apple_asm = Vec::new();
        Arm64Apple
            .emit_fn(
                &fn_r18_apple,
                &cfg_r18_apple,
                &mut r18_apple_ctx,
                &mut r18_apple_asm,
            )
            .unwrap();
        assert_eq!(
            String::from_utf8(r18_apple_asm).unwrap(),
            concat!(
                ".text\n",
                ".balign 4\n",
                "_avoid_r18:\n",
                "\thint\t#34\n",
                "\tmov\tx16, #40000\n",
                "\tsub\tsp, sp, x16\n",
                "\tstp\tx29, x30, [sp, -16]!\n",
                "\tmov\tx29, sp\n",
                "\tfmov\td31, x17\n",
                "\tmov\tx17, #36016\n",
                "\tadd\tx17, x29, x17\n",
                "\tstr\td31, [x17]\n",
                "\tldp\tx29, x30, [sp], 16\n",
                "\tmov\tx16, #40000\n",
                "\tadd\tsp, sp, x16\n",
                "\tret\n",
            )
        );

        let mut fn_r18_elf = fn_r18_apple.clone();
        let cfg_r18_elf = fillcfg(&mut fn_r18_elf, None);
        let mut r18_elf_ctx = EmitContext::new(TargetKind::Arm64);
        let mut r18_elf_asm = Vec::new();
        Arm64Elf
            .emit_fn(
                &fn_r18_elf,
                &cfg_r18_elf,
                &mut r18_elf_ctx,
                &mut r18_elf_asm,
            )
            .unwrap();
        assert_eq!(
            String::from_utf8(r18_elf_asm).unwrap(),
            concat!(
                ".text\n",
                "avoid_r18:\n",
                "\thint\t#34\n",
                "\tmov\tx16, #40000\n",
                "\tsub\tsp, sp, x16\n",
                "\tstp\tx29, x30, [sp, -16]!\n",
                "\tmov\tx29, sp\n",
                "\tmov\tx18, #36016\n",
                "\tadd\tx18, x29, x18\n",
                "\tstr\tx17, [x18]\n",
                "\tldp\tx29, x30, [sp], 16\n",
                "\tmov\tx16, #40000\n",
                "\tadd\tsp, sp, x16\n",
                "\tret\n",
                ".type avoid_r18, @function\n",
                ".size avoid_r18, .-avoid_r18\n",
            )
        );
    }

    #[test]
    fn arm64_emit_assembles_cleanly() {
        fn build_and_compile<T: TargetBackend>(target: &T) -> String {
            let mut emit_ctx = EmitContext::new(target.kind());
            let helper_sym = emit_ctx.interner.intern("sum_ddd");

            let mut types: IndexVec<qbe_ir::TypId, Typ> = IndexVec::new();
            let ddd = Typ::compute_layout(
                "ddd".into(),
                false,
                None,
                &[vec![
                    (FieldKind::Double, 1),
                    (FieldKind::Double, 1),
                    (FieldKind::Double, 1),
                ]],
                &types,
                "synth.ssa",
                1,
                0..1,
            )
            .unwrap();
            let ddd_id = types.push(ddd);

            let mut fn_ = make_fn("synth", target);
            fn_.lnk.export = true;
            fn_.lnk.align = Some(Align::ALIGN16);
            fn_.leaf = false;

            let b_start = fn_.blks.push(Blk::new("start"));
            let b_trap = fn_.blks.push(Blk::new("trap"));
            let b_ok = fn_.blks.push(Blk::new("ok"));
            fn_.start = b_start;

            let a = Ref::Tmp(fn_.new_tmp(Some("a"), Cls::Kw));
            let b = Ref::Tmp(fn_.new_tmp(Some("b"), Cls::Kw));
            let s_ptr = Ref::Tmp(fn_.new_tmp(Some("s"), Cls::Kl));
            let r_rem = Ref::Tmp(fn_.new_tmp(Some("rem"), Cls::Kw));
            let r_add = Ref::Tmp(fn_.new_tmp(Some("add"), Cls::Kw));
            let r_cmp = Ref::Tmp(fn_.new_tmp(Some("cmp"), Cls::Kw));
            let r_call = Ref::Tmp(fn_.new_tmp(Some("call"), Cls::Kd));
            let r_fadd = Ref::Tmp(fn_.new_tmp(Some("fadd"), Cls::Kd));
            let r_conv = Ref::Tmp(fn_.new_tmp(Some("conv"), Cls::Kw));
            let r_out = Ref::Tmp(fn_.new_tmp(Some("out"), Cls::Kw));

            let c_zero = Ref::Con(fn_.get_con(0));
            let c_f = Ref::Con(fn_.new_con(Con::double(3.5)));
            let c_helper = Ref::Con(fn_.new_con(Con::addr(
                Sym {
                    kind: SymKind::Glo,
                    id: helper_sym,
                },
                0,
            )));

            fn_.blks[b_start].ins = vec![
                Ins::new(Op::Par, ValCls::Kw, a, Ref::None, Ref::None),
                Ins::new(Op::Par, ValCls::Kw, b, Ref::None, Ref::None),
                Ins::new(Op::Parc, ValCls::Kl, s_ptr, Ref::Type(ddd_id), Ref::None),
                Ins::new(Op::Rem, ValCls::Kw, r_rem, a, b),
                Ins::new(Op::Add, ValCls::Kw, r_add, r_rem, b),
                Ins::new(Op::Ceqw, ValCls::Kw, r_cmp, r_add, c_zero),
            ];
            fn_.blks[b_start].jmp = Jmp::new(JmpKind::Jnz, r_cmp);
            fn_.blks[b_start].s1 = Some(b_trap);
            fn_.blks[b_start].s2 = Some(b_ok);

            fn_.blks[b_trap].jmp = Jmp::new(JmpKind::Hlt, Ref::None);

            fn_.blks[b_ok].ins = vec![
                Ins::new(Op::Argc, ValCls::Kl, Ref::None, Ref::Type(ddd_id), s_ptr),
                Ins::new(Op::Call, ValCls::Kd, r_call, c_helper, Ref::None),
                Ins::new(Op::Add, ValCls::Kd, r_fadd, r_call, c_f),
                Ins::new(Op::Dtosi, ValCls::Kw, r_conv, r_fadd, Ref::None),
                Ins::new(Op::Add, ValCls::Kw, r_out, r_conv, r_add),
            ];
            fn_.blks[b_ok].jmp = Jmp::new(JmpKind::Retw, r_out);

            target.abi0(&mut fn_, None).unwrap();
            let cfg = fillcfg(&mut fn_, None);
            let _ = filluse(&mut fn_, &cfg);
            target.abi1(&mut fn_, &types, None, None).unwrap();
            simpl(&mut fn_);
            let cfg = fillcfg(&mut fn_, None);
            let mut uses = filluse(&mut fn_, &cfg);
            target
                .isel(&mut fn_, &mut uses, &mut emit_ctx, None)
                .unwrap();
            let cfg = fillcfg(&mut fn_, None);
            let mut live = filllive(&fn_, &cfg, target, None);
            let mut loops = fillloop(&fn_, &cfg);
            fillcost(&mut fn_, &cfg, &loops, &mut live, None);
            let reg_live = spill(&mut fn_, &cfg, live, &loops, target, None).unwrap();
            rega(&mut fn_, &cfg, &mut loops, reg_live, target, None).unwrap();
            let cfg = fillcfg(&mut fn_, Some(&loops));
            simpljmp(&mut fn_, &cfg, &mut loops);
            let cfg = fillcfg(&mut fn_, Some(&loops));

            let mut asm = Vec::new();
            target.emit_fn(&fn_, &cfg, &mut emit_ctx, &mut asm).unwrap();
            target.emit_fin(&mut emit_ctx, &mut asm).unwrap();
            assert_eq!(emit_ctx.bb_id_base, fn_.rpo.len() as u32);
            String::from_utf8(asm).unwrap()
        }

        let elf_asm = build_and_compile(&Arm64Elf);
        let elf_obj = run_clang_assemble("aarch64-unknown-linux-gnu", &elf_asm);
        assert_eq!(&elf_obj[0..4], b"\x7fELF");
        assert_eq!(u16::from_le_bytes([elf_obj[18], elf_obj[19]]), 183);

        let apple_asm = build_and_compile(&Arm64Apple);
        let apple_obj = run_clang_assemble("aarch64-apple-darwin", &apple_asm);
        assert_eq!(&apple_obj[0..4], &[0xcf, 0xfa, 0xed, 0xfe]);
        assert_eq!(
            u32::from_le_bytes([apple_obj[4], apple_obj[5], apple_obj[6], apple_obj[7]]),
            0x0100_000c
        );
    }

    #[test]
    fn arm64_reg_info_logimm_and_dispatch() {
        assert_eq!(ARM64_REG_INFO.gpr0, R0);
        assert_eq!(ARM64_REG_INFO.ngpr, NGPR);
        assert_eq!(ARM64_REG_INFO.fpr0, V0);
        assert_eq!(ARM64_REG_INFO.nfpr, NFPR);
        assert_eq!(ARM64_REG_INFO.rglob, RGLOB);
        assert_eq!(ARM64_REG_INFO.nrglob, NRGLOB);
        assert_eq!(ARM64_REG_INFO.rsave, &ARM64_RSAVE);
        assert_eq!(ARM64_REG_INFO.nrsave, [NGPS, NFPS]);
        assert_eq!(NGPR, 32);
        assert_eq!(NFPR, 31);
        assert_eq!(NRGLOB, 4);
        assert_eq!([NGPS, NFPS], [20, 23]);
        assert_eq!(ARM64_RCLOB.len(), 18);
        assert_eq!(RGLOB, (1 << FP) | (1 << SP) | (1 << IP1) | (1 << R18));
        assert_eq!(IP0, 17);
        assert_eq!(LR, 31);
        assert_eq!(V30, 63);

        assert!(!arm64_logimm(0, ValCls::Kl));
        assert!(!arm64_logimm(u64::MAX, ValCls::Kl));
        assert!(!arm64_logimm(0, ValCls::Kw));
        assert!(!arm64_logimm(0xffff_ffff, ValCls::Kw));
        assert!(arm64_logimm(0x5555_5555_5555_5555, ValCls::Kl));
        assert!(arm64_logimm(0xaaaa_aaaa_aaaa_aaaa, ValCls::Kl));
        assert!(arm64_logimm((-16i64) as u64, ValCls::Kl));
        assert!(arm64_logimm(0x00ff_00ff, ValCls::Kw));
        assert!(!arm64_logimm(0x1234_5678, ValCls::Kw));
        assert!(arm64_logimm(0x8000_0001, ValCls::Kw));
        assert!(arm64_logimm(0x8000_0000_0000_0001, ValCls::Kl));
        assert!(arm64_logimm(0xf000_000f, ValCls::Kw));
        assert!(!arm64_logimm(0x1_0000_0000, ValCls::Kw));

        assert_eq!(
            Arm64Elf.ret_regs(Ref::Call((3 << 2) | 2)),
            (
                (1 << R0) | (1 << R1) | (1 << V0) | (1 << V1) | (1 << V2),
                [2, 3]
            )
        );
        assert_eq!(
            Arm64Elf.arg_regs(Ref::Call((1 << 14) | (1 << 13) | (2 << 9) | (3 << 5))),
            (
                (1 << R0) | (1 << R1) | (1 << R2) | (1 << R8) | (1 << R9) | (1 << V0) | (1 << V1),
                [5, 2]
            )
        );

        assert_eq!(
            Target::from_kind(TargetKind::Arm64).unwrap().name(),
            "arm64"
        );
        assert_eq!(
            Target::from_kind(TargetKind::Arm64Apple).unwrap().name(),
            "arm64_apple"
        );
    }

    #[test]
    fn arm64_isel_alloc_rounding_and_overflow() {
        let mut emit_ctx = EmitContext::new(TargetKind::Arm64);
        let mut fn_ = make_fn("alloc_round", &Arm64Elf);
        let b0 = fn_.blks.push(Blk::new("start"));
        fn_.start = b0;

        let s4 = fn_.new_tmp(Some("s4"), Cls::Kl);
        let s8 = fn_.new_tmp(Some("s8"), Cls::Kl);
        let s16 = fn_.new_tmp(Some("s16"), Cls::Kl);
        let c5 = Ref::Con(fn_.get_con(5));
        fn_.blks[b0].ins = vec![
            Ins::new(Op::Alloc16, ValCls::Kl, Ref::Tmp(s16), c5, Ref::None),
            Ins::new(Op::Alloc8, ValCls::Kl, Ref::Tmp(s8), c5, Ref::None),
            Ins::new(Op::Alloc4, ValCls::Kl, Ref::Tmp(s4), c5, Ref::None),
        ];
        fn_.blks[b0].jmp = Jmp::new(JmpKind::Ret0, Ref::Call(0));
        let cfg = fillcfg(&mut fn_, None);
        let mut uses = filluse(&mut fn_, &cfg);
        Arm64Elf
            .isel(&mut fn_, &mut uses, &mut emit_ctx, None)
            .unwrap();

        assert_eq!(fn_.tmps[s4].slot, Some(0));
        assert_eq!(fn_.tmps[s8].slot, Some(2));
        assert_eq!(fn_.tmps[s16].slot, Some(4));
        assert_eq!(fn_.slot, 8);

        let mut fn_big = make_fn("alloc_big", &Arm64Elf);
        let bb0 = fn_big.blks.push(Blk::new("start"));
        fn_big.start = bb0;
        let t_big = fn_big.new_tmp(Some("big"), Cls::Kl);
        let c_huge = Ref::Con(fn_big.get_con(i64::from(i32::MAX)));
        fn_big.blks[bb0].ins = vec![Ins::new(
            Op::Alloc16,
            ValCls::Kl,
            Ref::Tmp(t_big),
            c_huge,
            Ref::None,
        )];
        fn_big.blks[bb0].jmp = Jmp::new(JmpKind::Ret0, Ref::Call(0));
        let cfg_big = fillcfg(&mut fn_big, None);
        let mut uses_big = filluse(&mut fn_big, &cfg_big);
        let err = Arm64Elf
            .isel(&mut fn_big, &mut uses_big, &mut emit_ctx, None)
            .unwrap_err();
        match err {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "alloc_big");
                assert_eq!(message, "invalid alloc size 2147483647");
            }
            other => panic!("expected InvalidInput, got {other:?}"),
        }

        let mut fn_max = make_fn("alloc_max_valid", &Arm64Elf);
        let mb0 = fn_max.blks.push(Blk::new("start"));
        fn_max.start = mb0;
        let t_max = fn_max.new_tmp(Some("max"), Cls::Kl);
        let c_max_valid = Ref::Con(fn_max.get_con((MAX_ALLOC_BYTES - 1) as i64));
        fn_max.blks[mb0].ins = vec![Ins::new(
            Op::Alloc16,
            ValCls::Kl,
            Ref::Tmp(t_max),
            c_max_valid,
            Ref::None,
        )];
        fn_max.blks[mb0].jmp = Jmp::new(JmpKind::Ret0, Ref::Call(0));
        let cfg_max = fillcfg(&mut fn_max, None);
        let mut uses_max = filluse(&mut fn_max, &cfg_max);
        Arm64Elf
            .isel(&mut fn_max, &mut uses_max, &mut emit_ctx, None)
            .unwrap();
        assert_eq!(fn_max.tmps[t_max].slot, Some(0));
        assert_eq!(fn_max.slot, (MAX_ALLOC_BYTES / 4) as i32);
        assert_eq!(fn_max.blks[mb0].ins, vec![]);
    }

    #[test]
    fn arm64_vaarg_split_loop_info_and_apple_varargs() {
        let types: IndexVec<qbe_ir::TypId, Typ> = IndexVec::new();

        let mut fn_elf = make_fn("va_elf", &Arm64Elf);
        fn_elf.vararg = true;
        let b0 = fn_elf.blks.push(Blk::new("start"));
        fn_elf.start = b0;
        let ap = Ref::Tmp(fn_elf.new_tmp(Some("ap"), Cls::Kl));
        let v = Ref::Tmp(fn_elf.new_tmp(Some("v"), Cls::Kw));
        fn_elf.blks[b0].ins = vec![
            Ins::new(Op::Par, ValCls::Kl, ap, Ref::None, Ref::None),
            Ins::new(Op::Vastart, ValCls::Kw, Ref::None, ap, Ref::None),
            Ins::new(Op::Vaarg, ValCls::Kw, v, ap, Ref::None),
        ];
        fn_elf.blks[b0].jmp = Jmp::new(JmpKind::Retw, v);

        let cfg = fillcfg(&mut fn_elf, None);
        let mut loop_info = fillloop(&fn_elf, &cfg);
        loop_info.weight.set(b0, 10);

        Arm64Elf
            .abi1(&mut fn_elf, &types, Some(&mut loop_info), None)
            .unwrap();
        assert_eq!(fn_elf.blks.len(), 4);
        assert_eq!(loop_info.weight[qbe_ir::BlkId(0)], 10);
        assert_eq!(loop_info.weight[qbe_ir::BlkId(1)], 10);
        assert_eq!(loop_info.weight[qbe_ir::BlkId(2)], 10);
        assert_eq!(loop_info.weight[qbe_ir::BlkId(3)], 10);
        assert_eq!(
            fn_elf.rpo,
            vec![
                qbe_ir::BlkId(0),
                qbe_ir::BlkId(3),
                qbe_ir::BlkId(2),
                qbe_ir::BlkId(1),
            ]
        );

        let mut fn_apple = make_fn("va_apple", &Arm64Apple);
        fn_apple.vararg = true;
        let ab0 = fn_apple.blks.push(Blk::new("start"));
        fn_apple.start = ab0;
        let ap_a = Ref::Tmp(fn_apple.new_tmp(Some("ap"), Cls::Kl));
        let v_a = Ref::Tmp(fn_apple.new_tmp(Some("v"), Cls::Kw));
        fn_apple.blks[ab0].ins = vec![
            Ins::new(Op::Par, ValCls::Kl, ap_a, Ref::None, Ref::None),
            Ins::new(Op::Vastart, ValCls::Kw, Ref::None, ap_a, Ref::None),
            Ins::new(Op::Vaarg, ValCls::Kw, v_a, ap_a, Ref::None),
        ];
        fn_apple.blks[ab0].jmp = Jmp::new(JmpKind::Retw, v_a);
        let _ = fillcfg(&mut fn_apple, None);
        Arm64Apple.abi1(&mut fn_apple, &types, None, None).unwrap();
        assert_eq!(fn_apple.blks.len(), 1);
        assert_eq!(
            fn_apple.blks[ab0]
                .ins
                .iter()
                .map(|i| i.op)
                .collect::<Vec<_>>(),
            vec![
                Op::Copy,
                Op::Addr,
                Op::Add,
                Op::Storel,
                Op::Load,
                Op::Load,
                Op::Add,
                Op::Storel,
                Op::Copy,
            ]
        );
    }

    #[test]
    fn arm64_cptr_call_dummy_copy_and_isel_debug_sink() {
        let mut emit_ctx = EmitContext::new(TargetKind::Arm64);
        let callee_sym = emit_ctx.interner.intern("big_ret");

        let mut types: IndexVec<qbe_ir::TypId, Typ> = IndexVec::new();
        let big = Typ::compute_layout(
            "big".into(),
            false,
            None,
            &[vec![(FieldKind::Long, 3)]],
            &types,
            "cptr.ssa",
            1,
            0..1,
        )
        .unwrap();
        let big_id = types.push(big);

        let mut fn_ = make_fn("caller_cptr", &Arm64Elf);
        let b0 = fn_.blks.push(Blk::new("start"));
        fn_.start = b0;
        let ret_ptr = Ref::Tmp(fn_.new_tmp(Some("ret"), Cls::Kl));
        let fp_val = Ref::Tmp(fn_.new_tmp(Some("fp"), Cls::Kd));
        let c_callee = Ref::Con(fn_.new_con(Con::addr(
            Sym {
                kind: SymKind::Glo,
                id: callee_sym,
            },
            0,
        )));
        let c_flt = Ref::Con(fn_.new_con(Con::double(2.25)));

        fn_.blks[b0].ins = vec![
            Ins::new(Op::Call, ValCls::Kl, ret_ptr, c_callee, Ref::Type(big_id)),
            Ins::new(Op::Add, ValCls::Kd, fp_val, c_flt, c_flt),
        ];
        fn_.blks[b0].jmp = Jmp::new(JmpKind::Retd, fp_val);

        Arm64Elf.abi0(&mut fn_, None).unwrap();
        let _ = fillcfg(&mut fn_, None);
        Arm64Elf.abi1(&mut fn_, &types, None, None).unwrap();

        let call_pos = fn_.blks[b0]
            .ins
            .iter()
            .position(|i| i.op == Op::Call)
            .expect("call instruction present");
        assert_eq!(
            fn_.blks[b0].ins[call_pos - 1],
            Ins::new(
                Op::Copy,
                ValCls::Kl,
                Ref::Tmp(TmpId(u32::from(R8))),
                ret_ptr,
                Ref::None,
            )
        );
        assert_eq!(
            fn_.blks[b0].ins[call_pos + 1],
            Ins::new(
                Op::Copy,
                ValCls::Kw,
                Ref::None,
                Ref::Tmp(TmpId(u32::from(R0))),
                Ref::None,
            )
        );

        simpl(&mut fn_);
        let cfg = fillcfg(&mut fn_, None);
        let mut uses = filluse(&mut fn_, &cfg);
        let mut dbg_buf = Vec::new();
        {
            let mut sink = qbe_ir::DebugSink {
                flags: DebugFlags::I,
                out: &mut dbg_buf,
            };
            Arm64Elf
                .isel(&mut fn_, &mut uses, &mut emit_ctx, Some(&mut sink))
                .unwrap();
        }
        assert_eq!(emit_ctx.fp_pool.len(), 1);
        assert_eq!(emit_ctx.fp_pool[0].bits, 2.25f64.to_bits());
        assert_eq!(emit_ctx.fp_pool[0].size, 8);
        assert_eq!(
            emit_ctx.interner.lookup("\".Lfp0\""),
            Some(qbe_ir::SymId(1))
        );
        let mut expected_dbg = Vec::new();
        writeln!(&mut expected_dbg, "\n> After instruction selection:").unwrap();
        print_fn(&fn_, &emit_ctx.interner, &mut expected_dbg).unwrap();
        assert_eq!(
            String::from_utf8(dbg_buf).unwrap(),
            String::from_utf8(expected_dbg).unwrap()
        );
    }

    #[test]
    fn arm64_ext_symbol_offsets_isel_and_assemble() {
        fn compile_ext_offset(fn_name: &str, offset: i64) -> String {
            let mut emit_ctx = EmitContext::new(TargetKind::Arm64);
            let ext_sym = emit_ctx.interner.intern("ext_sym");
            let types: IndexVec<qbe_ir::TypId, Typ> = IndexVec::new();

            let mut fn_ = make_fn(fn_name, &Arm64Elf);
            fn_.lnk.export = true;
            let b0 = fn_.blks.push(Blk::new("start"));
            fn_.start = b0;
            let c_ext = Ref::Con(fn_.new_con(Con::addr(
                Sym {
                    kind: SymKind::Ext,
                    id: ext_sym,
                },
                offset,
            )));
            let out = Ref::Tmp(fn_.new_tmp(Some("out"), Cls::Kl));
            fn_.blks[b0].ins = vec![Ins::new(Op::Copy, ValCls::Kl, out, c_ext, Ref::None)];
            fn_.blks[b0].jmp = Jmp::new(JmpKind::Retl, out);

            Arm64Elf.abi0(&mut fn_, None).unwrap();
            let cfg = fillcfg(&mut fn_, None);
            let _ = filluse(&mut fn_, &cfg);
            Arm64Elf.abi1(&mut fn_, &types, None, None).unwrap();
            simpl(&mut fn_);
            let cfg = fillcfg(&mut fn_, None);
            let mut uses = filluse(&mut fn_, &cfg);
            Arm64Elf
                .isel(&mut fn_, &mut uses, &mut emit_ctx, None)
                .unwrap();
            let cfg = fillcfg(&mut fn_, None);
            let mut live = filllive(&fn_, &cfg, &Arm64Elf, None);
            let mut loops = fillloop(&fn_, &cfg);
            fillcost(&mut fn_, &cfg, &loops, &mut live, None);
            let reg_live = spill(&mut fn_, &cfg, live, &loops, &Arm64Elf, None).unwrap();
            rega(&mut fn_, &cfg, &mut loops, reg_live, &Arm64Elf, None).unwrap();
            let cfg = fillcfg(&mut fn_, Some(&loops));
            simpljmp(&mut fn_, &cfg, &mut loops);
            let cfg = fillcfg(&mut fn_, Some(&loops));

            let mut asm = Vec::new();
            Arm64Elf
                .emit_fn(&fn_, &cfg, &mut emit_ctx, &mut asm)
                .unwrap();
            String::from_utf8(asm).unwrap()
        }

        let neg8_asm = compile_ext_offset("ext_neg8", -8);
        assert_eq!(
            neg8_asm,
            concat!(
                ".text\n",
                ".globl ext_neg8\n",
                "ext_neg8:\n",
                "\thint\t#34\n",
                "\tstp\tx29, x30, [sp, -16]!\n",
                "\tmov\tx29, sp\n",
                "\tadrp\tx0, :got:ext_sym\n",
                "\tldr\tx0, [x0, #:got_lo12:ext_sym]\n",
                "\tsub\tx0, x0, #8\n",
                "\tldp\tx29, x30, [sp], 16\n",
                "\tret\n",
                ".type ext_neg8, @function\n",
                ".size ext_neg8, .-ext_neg8\n",
            )
        );

        let off4097_asm = compile_ext_offset("ext_4097", 4097);
        assert_eq!(
            off4097_asm,
            concat!(
                ".text\n",
                ".globl ext_4097\n",
                "ext_4097:\n",
                "\thint\t#34\n",
                "\tstp\tx29, x30, [sp, -16]!\n",
                "\tmov\tx29, sp\n",
                "\tadrp\tx0, :got:ext_sym\n",
                "\tldr\tx0, [x0, #:got_lo12:ext_sym]\n",
                "\tmov\tx1, #4097\n",
                "\tadd\tx0, x0, x1\n",
                "\tldp\tx29, x30, [sp], 16\n",
                "\tret\n",
                ".type ext_4097, @function\n",
                ".size ext_4097, .-ext_4097\n",
            )
        );

        let off_big_asm = compile_ext_offset("ext_big", 0x100_0000);
        assert_eq!(
            off_big_asm,
            concat!(
                ".text\n",
                ".globl ext_big\n",
                "ext_big:\n",
                "\thint\t#34\n",
                "\tstp\tx29, x30, [sp, -16]!\n",
                "\tmov\tx29, sp\n",
                "\tadrp\tx0, :got:ext_sym\n",
                "\tldr\tx0, [x0, #:got_lo12:ext_sym]\n",
                "\tmov\tx1, #16777216\n",
                "\tadd\tx0, x0, x1\n",
                "\tldp\tx29, x30, [sp], 16\n",
                "\tret\n",
                ".type ext_big, @function\n",
                ".size ext_big, .-ext_big\n",
            )
        );

        let combined = format!("{neg8_asm}{off4097_asm}{off_big_asm}");
        let obj = run_clang_assemble("aarch64-unknown-linux-gnu", &combined);
        assert_eq!(&obj[0..4], b"\x7fELF");
        assert_eq!(u16::from_le_bytes([obj[18], obj[19]]), 183);
    }

    #[test]
    fn arm64_fp_slot_to_slot_copy_uses_v31() {
        fn build_fp_slot_copy(target: &impl TargetBackend) -> String {
            let mut emit_ctx = EmitContext::new(target.kind());
            let mut fn_ = make_fn("fp_slot_copy", target);
            fn_.lnk.export = true;
            fn_.slot = 4;
            let b0 = fn_.blks.push(Blk::new("start"));
            fn_.start = b0;
            fn_.blks[b0].ins = vec![
                Ins::new(Op::Copy, ValCls::Kd, Ref::Slot(0), Ref::Slot(2), Ref::None),
                Ins::new(Op::Copy, ValCls::Ks, Ref::Slot(0), Ref::Slot(1), Ref::None),
            ];
            fn_.blks[b0].jmp = Jmp::new(JmpKind::Ret0, Ref::Call(0));
            let cfg = fillcfg(&mut fn_, None);

            let mut asm = Vec::new();
            target.emit_fn(&fn_, &cfg, &mut emit_ctx, &mut asm).unwrap();
            String::from_utf8(asm).unwrap()
        }

        let elf_asm = build_fp_slot_copy(&Arm64Elf);
        assert_eq!(
            elf_asm,
            concat!(
                ".text\n",
                ".globl fp_slot_copy\n",
                "fp_slot_copy:\n",
                "\thint\t#34\n",
                "\tstp\tx29, x30, [sp, -32]!\n",
                "\tmov\tx29, sp\n",
                "\tldr\td31, [x29, 24]\n",
                "\tstr\td31, [x29, 16]\n",
                "\tldr\ts31, [x29, 20]\n",
                "\tstr\ts31, [x29, 16]\n",
                "\tldp\tx29, x30, [sp], 32\n",
                "\tret\n",
                ".type fp_slot_copy, @function\n",
                ".size fp_slot_copy, .-fp_slot_copy\n",
            )
        );
        let elf_obj = run_clang_assemble("aarch64-unknown-linux-gnu", &elf_asm);
        assert_eq!(&elf_obj[0..4], b"\x7fELF");
        assert_eq!(u16::from_le_bytes([elf_obj[18], elf_obj[19]]), 183);

        let apple_asm = build_fp_slot_copy(&Arm64Apple);
        assert_eq!(
            apple_asm,
            concat!(
                ".text\n",
                ".balign 4\n",
                ".globl _fp_slot_copy\n",
                "_fp_slot_copy:\n",
                "\thint\t#34\n",
                "\tstp\tx29, x30, [sp, -32]!\n",
                "\tmov\tx29, sp\n",
                "\tldr\td31, [x29, 24]\n",
                "\tstr\td31, [x29, 16]\n",
                "\tldr\ts31, [x29, 20]\n",
                "\tstr\ts31, [x29, 16]\n",
                "\tldp\tx29, x30, [sp], 32\n",
                "\tret\n",
            )
        );
        let apple_obj = run_clang_assemble("aarch64-apple-darwin", &apple_asm);
        assert_eq!(&apple_obj[0..4], &[0xcf, 0xfa, 0xed, 0xfe]);
        assert_eq!(
            u32::from_le_bytes([apple_obj[4], apple_obj[5], apple_obj[6], apple_obj[7]]),
            0x0100_000c
        );
    }

    #[test]
    fn arm64_abi_rejects_orphaned_arg_opcodes() {
        let types: IndexVec<qbe_ir::TypId, Typ> = IndexVec::new();
        [Op::Argsb, Op::Arge, Op::Argv]
            .into_iter()
            .for_each(|arg_op| {
                let mut fn_ = make_fn("orphan_arg", &Arm64Elf);
                let b0 = fn_.blks.push(Blk::new("start"));
                fn_.start = b0;
                let v = Ref::Tmp(fn_.new_tmp(Some("v"), Cls::Kw));
                fn_.blks[b0].ins = vec![Ins::new(arg_op, ValCls::Kw, Ref::None, v, Ref::None)];
                fn_.blks[b0].jmp = Jmp::new(JmpKind::Ret0, Ref::Call(0));
                let _ = fillcfg(&mut fn_, None);
                let err = Arm64Elf.abi1(&mut fn_, &types, None, None).unwrap_err();
                match err {
                    CompileError::Internal { pass, message } => {
                        assert_eq!(pass, "arm64_abi");
                        assert_eq!(message, format!("stray {arg_op:?} without call"));
                    }
                    other => panic!("expected Internal error for {arg_op:?}, got {other:?}"),
                }
            });
    }
}
