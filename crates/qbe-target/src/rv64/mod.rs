//! RV64 (`rv64` ELF LP64D) backend.

pub mod abi;
pub mod emit;
pub mod isel;
pub mod reg;

use std::io::Write;

use qbe_ir::{
    CfgInfo, CompileError, DebugCtx, DebugSink, EmitContext, Fn, IndexVec, LoopInfo, Op, Ref,
    RegInfo, TargetKind, TargetSpec, Typ, TypId, UseInfo,
};

use crate::backend::TargetBackend;
use crate::rv64::abi::{rv64_abi, rv64_argregs, rv64_retregs};
use crate::rv64::emit::rv64_emit_fn;
use crate::rv64::isel::rv64_isel;
use crate::rv64::reg::RV64_REG_INFO;

/// RISC-V 64-bit ELF LP64D backend (`rv64`).
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, Default)]
pub struct Rv64Elf;

impl TargetSpec for Rv64Elf {
    fn kind(&self) -> TargetKind {
        TargetKind::Rv64
    }

    fn name(&self) -> &'static str {
        "rv64"
    }

    fn reg_info(&self) -> RegInfo {
        RV64_REG_INFO
    }

    fn ret_regs(&self, call_ref: Ref) -> (u64, [u8; 2]) {
        rv64_retregs(call_ref)
    }

    fn arg_regs(&self, call_ref: Ref) -> (u64, [u8; 2]) {
        rv64_argregs(call_ref)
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

impl TargetBackend for Rv64Elf {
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
        rv64_abi(fn_, types, loop_info, dbg)
    }

    fn isel(
        &self,
        fn_: &mut Fn,
        use_info: &mut UseInfo,
        emit_ctx: &mut EmitContext,
        dbg: Option<&mut DebugSink<'_>>,
    ) -> Result<(), CompileError> {
        rv64_isel(fn_, use_info, emit_ctx, dbg)
    }

    fn emit_fn(
        &self,
        fn_: &Fn,
        cfg: &CfgInfo,
        emit_ctx: &mut EmitContext,
        out: &mut dyn Write,
    ) -> Result<(), CompileError> {
        rv64_emit_fn(fn_, cfg, emit_ctx, out)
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

#[cfg(test)]
mod tests {
    use std::io::Write;
    use std::process::{Command, Stdio};

    use qbe_ir::{
        Align, Blk, Cls, CompileError, Con, EmitContext, FieldKind, Fn, IndexVec, Ins, Jmp,
        JmpKind, Lnk, MAX_ALLOC_BYTES, Op, Ref, Sym, SymKind, TargetKind, TargetSpec, TmpId, Typ,
        TypId, ValCls,
    };
    use qbe_opt::{fillcfg, fillcost, filllive, fillloop, filluse, rega, simpl, simpljmp, spill};
    use tempfile::tempdir;

    use crate::rv64::abi::{CFPINT, CPTR, CSTK1, CSTK2, Class, argsclass, typclass};
    use crate::rv64::reg::{
        A0, A1, A7, FA0, FA1, FA6, FA7, FP, FS0, FS11, FT0, FT10, FT11, GP, NCLR, NFPR, NFPS, NGPR,
        NGPS, NRGLOB, RA, RGLOB, RV64_OP_IMM, RV64_RCLOB, RV64_REG_INFO, RV64_RSAVE, S1, S11, SP,
        T0, T5, T6, TP,
    };
    use crate::{
        Amd64Apple, Amd64Sysv, Amd64Win, Arm64Apple, Arm64Elf, Rv64Elf, Target, TargetBackend,
    };

    fn make_fn(name: &str) -> Fn {
        let mut fn_ = Fn::new(name, Lnk::default());
        fn_.bind_target_regs(Rv64Elf.reg_info());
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

    fn assert_elf64_riscv_object(obj: &[u8]) {
        assert_eq!(&obj[0..4], b"\x7fELF");
        assert_eq!(obj[4], 2);
        assert_eq!(obj[5], 1);
        assert_eq!(u16::from_le_bytes([obj[18], obj[19]]), 243);
    }

    #[test]
    fn rv64_lp64d_8th_register_boundary_bugfix() {
        let mut types: IndexVec<TypId, Typ> = IndexVec::new();

        let ty_sl = Typ::compute_layout(
            "sl".into(),
            false,
            None,
            &[vec![(FieldKind::Single, 1), (FieldKind::Long, 1)]],
            &types,
            "boundary.ssa",
            1,
            0..1,
        )
        .unwrap();
        let sl_id = types.push(ty_sl);

        let ty_dd = Typ::compute_layout(
            "dd".into(),
            false,
            None,
            &[vec![(FieldKind::Double, 2)]],
            &types,
            "boundary.ssa",
            2,
            0..1,
        )
        .unwrap();
        let dd_id = types.push(ty_dd);

        let ty_d = Typ::compute_layout(
            "d1".into(),
            false,
            None,
            &[vec![(FieldKind::Double, 1)]],
            &types,
            "boundary.ssa",
            3,
            0..1,
        )
        .unwrap();
        let d_id = types.push(ty_d);

        let ty_ll = Typ::compute_layout(
            "ll".into(),
            false,
            None,
            &[vec![(FieldKind::Long, 2)]],
            &types,
            "boundary.ssa",
            4,
            0..1,
        )
        .unwrap();
        let ll_id = types.push(ty_ll);

        let ty_uw = Typ::compute_layout(
            "uw".into(),
            true,
            None,
            &[vec![(FieldKind::Word, 1)]],
            &types,
            "boundary.ssa",
            5,
            0..1,
        )
        .unwrap();
        let uw_id = types.push(ty_uw);

        let ty_fi3 = Typ::compute_layout(
            "fi3".into(),
            false,
            None,
            &[vec![(FieldKind::Single, 1), (FieldKind::Typ(uw_id), 1)]],
            &types,
            "boundary.ssa",
            6,
            0..1,
        )
        .unwrap();
        let fi3_id = types.push(ty_fi3);

        let ty_align32 = Typ::compute_layout(
            "al32".into(),
            false,
            Some(Align::from_log2(5).unwrap()),
            &[vec![(FieldKind::Long, 1)]],
            &types,
            "boundary.ssa",
            7,
            0..1,
        )
        .unwrap();
        let align32_id = types.push(ty_align32);

        let mut ins_sl: Vec<Ins> = (0..7)
            .map(|_| Ins::new(Op::Arg, ValCls::Kl, Ref::None, Ref::CON_Z, Ref::None))
            .chain((0..7).map(|_| Ins::new(Op::Arg, ValCls::Ks, Ref::None, Ref::CON_Z, Ref::None)))
            .collect();
        ins_sl.push(Ins::new(
            Op::Argc,
            ValCls::Kl,
            Ref::None,
            Ref::Type(sl_id),
            Ref::CON_Z,
        ));
        let (cty_sl, classes_sl) = argsclass(&ins_sl, &types, false).unwrap();
        assert_eq!(cty_sl, (8 << 8) | (8 << 4));
        assert_eq!(
            classes_sl.last().unwrap(),
            &Class {
                class: 0,
                ty_size: 16,
                ty_align: Align::ALIGN8,
                reg: [FA7, A7],
                cls: [ValCls::Ks, ValCls::Kl],
                off: [0, 8],
                ngp: 1,
                nfp: 1,
                nreg: 2,
            }
        );

        let mut ins_dd: Vec<Ins> = (0..6)
            .map(|_| Ins::new(Op::Arg, ValCls::Kd, Ref::None, Ref::CON_Z, Ref::None))
            .collect();
        ins_dd.push(Ins::new(
            Op::Argc,
            ValCls::Kl,
            Ref::None,
            Ref::Type(dd_id),
            Ref::CON_Z,
        ));
        let (cty_dd, classes_dd) = argsclass(&ins_dd, &types, false).unwrap();
        assert_eq!(cty_dd, 8 << 8);
        assert_eq!(
            classes_dd.last().unwrap(),
            &Class {
                class: 0,
                ty_size: 16,
                ty_align: Align::ALIGN8,
                reg: [FA6, FA7],
                cls: [ValCls::Kd, ValCls::Kd],
                off: [0, 8],
                ngp: 0,
                nfp: 2,
                nreg: 2,
            }
        );

        let mut ins_d: Vec<Ins> = (0..7)
            .map(|_| Ins::new(Op::Arg, ValCls::Kd, Ref::None, Ref::CON_Z, Ref::None))
            .collect();
        ins_d.push(Ins::new(
            Op::Argc,
            ValCls::Kl,
            Ref::None,
            Ref::Type(d_id),
            Ref::CON_Z,
        ));
        let (cty_d, classes_d) = argsclass(&ins_d, &types, false).unwrap();
        assert_eq!(cty_d, 8 << 8);
        assert_eq!(
            classes_d.last().unwrap(),
            &Class {
                class: 0,
                ty_size: 8,
                ty_align: Align::ALIGN8,
                reg: [FA7, 0],
                cls: [ValCls::Kd, ValCls::Kw],
                off: [0, 0],
                ngp: 0,
                nfp: 1,
                nreg: 1,
            }
        );

        // Nested union inside struct disqualifies FP-struct classification (abi8.ssa :fi3).
        assert_eq!(
            typclass(&types[fi3_id], &types, true, 0, 0).unwrap(),
            Class {
                class: 0,
                ty_size: 8,
                ty_align: Align::ALIGN4,
                reg: [A0, 0],
                cls: [ValCls::Kl, ValCls::Kw],
                off: [0, 0],
                ngp: 1,
                nfp: 0,
                nreg: 1,
            }
        );

        let mut ins_straddle: Vec<Ins> = (0..7)
            .map(|_| Ins::new(Op::Arg, ValCls::Kl, Ref::None, Ref::CON_Z, Ref::None))
            .collect();
        ins_straddle.push(Ins::new(
            Op::Argc,
            ValCls::Kl,
            Ref::None,
            Ref::Type(ll_id),
            Ref::CON_Z,
        ));
        let (cty_straddle, classes_straddle) = argsclass(&ins_straddle, &types, false).unwrap();
        assert_eq!(cty_straddle, 8 << 4);
        assert_eq!(
            classes_straddle.last().unwrap(),
            &Class {
                class: CSTK2,
                ty_size: 16,
                ty_align: Align::ALIGN8,
                reg: [A7, 0],
                cls: [ValCls::Kl, ValCls::Kl],
                off: [0, 8],
                ngp: 2,
                nfp: 0,
                nreg: 1,
            }
        );

        let ins_fpint: Vec<Ins> = (0..9)
            .map(|_| Ins::new(Op::Arg, ValCls::Ks, Ref::None, Ref::CON_Z, Ref::None))
            .collect();
        let (cty_fpint, classes_fpint) = argsclass(&ins_fpint, &types, false).unwrap();
        assert_eq!(cty_fpint, (8 << 8) | (1 << 4));
        assert_eq!(
            classes_fpint.last().unwrap(),
            &Class {
                class: CFPINT,
                ty_size: 0,
                ty_align: Align::BYTE,
                reg: [A0, 0],
                cls: [ValCls::Ks, ValCls::Kw],
                off: [0, 0],
                ngp: 0,
                nfp: 0,
                nreg: 0,
            }
        );

        // Alignment > 16 returns Err(CompileError::InvalidInput).
        let err_align = typclass(&types[align32_id], &types, true, 0, 0).unwrap_err();
        match err_align {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "rv64_abi");
                assert_eq!(message, "alignments larger than 16 are not supported");
            }
            other => panic!("expected InvalidInput for align > 16, got {other:?}"),
        }

        // Large / dark / empty types pass by pointer (CPTR).
        let dark0 = Typ::dark("dark0".into(), Align::BYTE, 0);
        assert_eq!(
            typclass(&dark0, &types, true, 0, 0).unwrap(),
            Class {
                class: CPTR,
                ty_size: 0,
                ty_align: Align::BYTE,
                reg: [A0, 0],
                cls: [ValCls::Kl, ValCls::Kw],
                off: [0, 0],
                ngp: 1,
                nfp: 0,
                nreg: 1,
            }
        );

        // Overflow struct (nfp=1, ngp=0 remaining) falls back to CSTK1|CSTK2.
        let mut ins_overflow: Vec<Ins> = (0..8)
            .map(|_| Ins::new(Op::Arg, ValCls::Kl, Ref::None, Ref::CON_Z, Ref::None))
            .chain((0..7).map(|_| Ins::new(Op::Arg, ValCls::Ks, Ref::None, Ref::CON_Z, Ref::None)))
            .collect();
        ins_overflow.push(Ins::new(
            Op::Argc,
            ValCls::Kl,
            Ref::None,
            Ref::Type(sl_id),
            Ref::CON_Z,
        ));
        let (cty_ov, classes_ov) = argsclass(&ins_overflow, &types, false).unwrap();
        assert_eq!(cty_ov, (7 << 8) | (8 << 4));
        assert_eq!(
            classes_ov.last().unwrap(),
            &Class {
                class: CSTK1 | CSTK2,
                ty_size: 16,
                ty_align: Align::ALIGN8,
                reg: [0, 0],
                cls: [ValCls::Kl, ValCls::Kl],
                off: [0, 8],
                ngp: 2,
                nfp: 0,
                nreg: 0,
            }
        );

        // env + varargs rejected at call site and callee site.
        let ins_env_va = vec![
            Ins::new(Op::Arge, ValCls::Kl, Ref::None, Ref::CON_Z, Ref::None),
            Ins::new(Op::Argv, ValCls::Kw, Ref::None, Ref::None, Ref::None),
            Ins::new(Op::Arg, ValCls::Kw, Ref::None, Ref::CON_Z, Ref::None),
        ];
        match argsclass(&ins_env_va, &types, false).unwrap_err() {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "rv64_abi");
                assert_eq!(message, "can't use env with varargs");
            }
            other => panic!("expected InvalidInput for env+varargs call, got {other:?}"),
        }

        let mut fn_env_va = make_fn("env_va");
        fn_env_va.vararg = true;
        let b0 = fn_env_va.blks.push(Blk::new("start"));
        fn_env_va.start = b0;
        let p_env = Ref::Tmp(fn_env_va.new_tmp(Some("e"), Cls::Kl));
        fn_env_va.blks[b0].ins = vec![Ins::new(Op::Pare, ValCls::Kl, p_env, Ref::None, Ref::None)];
        fn_env_va.blks[b0].jmp = Jmp::new(JmpKind::Ret0, Ref::None);
        let _ = fillcfg(&mut fn_env_va, None);
        match Rv64Elf
            .abi1(&mut fn_env_va, &types, None, None)
            .unwrap_err()
        {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "rv64_abi");
                assert_eq!(message, "can't use env with varargs");
            }
            other => panic!("expected InvalidInput for env+varargs callee, got {other:?}"),
        }
    }

    #[test]
    fn rv64_ocopy_slot_to_slot_and_con_safe_lowering() {
        let mut emit_ctx = EmitContext::new(TargetKind::Rv64);
        let glo_sym = emit_ctx.interner.intern("glo_sym");

        let mut fn_ = make_fn("slot_copy");
        fn_.slot = 600;
        let b0 = fn_.blks.push(Blk::new("start"));
        fn_.start = b0;

        let c_w = Ref::Con(fn_.get_con(42));
        let c_l = Ref::Con(fn_.get_con(0x1234_5678_9abc_def0_u64 as i64));
        let c_addr = Ref::Con(fn_.new_con(Con::addr(
            Sym {
                kind: SymKind::Glo,
                id: glo_sym,
            },
            8,
        )));
        let c_s = Ref::Con(fn_.new_con(Con::single(1.5)));
        let c_d = Ref::Con(fn_.new_con(Con::double(-2.5)));

        fn_.blks[b0].ins = vec![
            Ins::new(
                Op::Copy,
                ValCls::Kw,
                Ref::Slot(596),
                Ref::Slot(592),
                Ref::None,
            ),
            Ins::new(
                Op::Copy,
                ValCls::Kl,
                Ref::Slot(596),
                Ref::Slot(0),
                Ref::None,
            ),
            Ins::new(Op::Copy, ValCls::Kw, Ref::Slot(0), Ref::Slot(4), Ref::None),
            Ins::new(
                Op::Copy,
                ValCls::Kl,
                Ref::Slot(-300),
                Ref::Slot(0),
                Ref::None,
            ),
            Ins::new(
                Op::Copy,
                ValCls::Ks,
                Ref::Slot(0),
                Ref::Slot(592),
                Ref::None,
            ),
            Ins::new(
                Op::Copy,
                ValCls::Kd,
                Ref::Slot(596),
                Ref::Slot(0),
                Ref::None,
            ),
            Ins::new(Op::Copy, ValCls::Kw, Ref::Slot(596), c_w, Ref::None),
            Ins::new(Op::Copy, ValCls::Kl, Ref::Slot(0), c_l, Ref::None),
            Ins::new(Op::Copy, ValCls::Kl, Ref::Slot(0), c_addr, Ref::None),
            Ins::new(Op::Copy, ValCls::Ks, Ref::Slot(596), c_s, Ref::None),
            Ins::new(Op::Copy, ValCls::Kd, Ref::Slot(0), c_d, Ref::None),
        ];
        fn_.blks[b0].jmp = Jmp::new(JmpKind::Ret0, Ref::Call(0));
        let cfg = fillcfg(&mut fn_, None);

        let mut buf = Vec::new();
        Rv64Elf
            .emit_fn(&fn_, &cfg, &mut emit_ctx, &mut buf)
            .unwrap();
        let asm = String::from_utf8(buf).unwrap();

        let expected_asm = concat!(
            ".text\n",
            "slot_copy:\n",
            "\tsd fp, -16(sp)\n",
            "\tsd ra, -8(sp)\n",
            "\tadd fp, sp, -16\n",
            "\tli t6, 2416\n",
            "\tsub sp, sp, t6\n",
            "\tlw t6, -32(fp)\n",
            "\tsw t6, -16(fp)\n",
            "\tli t6, -2400\n",
            "\tadd t6, fp, t6\n",
            "\tld t6, 0(t6)\n",
            "\tsd t6, -16(fp)\n",
            "\tli t6, -2384\n",
            "\tadd t6, fp, t6\n",
            "\tflw ft11, 0(t6)\n",
            "\tli t6, -2400\n",
            "\tadd t6, fp, t6\n",
            "\tfsw ft11, 0(t6)\n",
            "\tli t6, -2400\n",
            "\tadd t6, fp, t6\n",
            "\tfld ft11, 0(t6)\n",
            "\tli t6, 2400\n",
            "\tadd t6, fp, t6\n",
            "\tfsd ft11, 0(t6)\n",
            "\tflw ft11, -32(fp)\n",
            "\tli t6, -2400\n",
            "\tadd t6, fp, t6\n",
            "\tfsw ft11, 0(t6)\n",
            "\tli t6, -2400\n",
            "\tadd t6, fp, t6\n",
            "\tfld ft11, 0(t6)\n",
            "\tfsd ft11, -16(fp)\n",
            "\tli t6, 42\n",
            "\tsw t6, -16(fp)\n",
            "\tli t6, 1311768467463790320\n",
            "\tfmv.d.x ft11, t6\n",
            "\tli t6, -2400\n",
            "\tadd t6, fp, t6\n",
            "\tfsd ft11, 0(t6)\n",
            "\tlla t6, glo_sym+8\n",
            "\tfmv.d.x ft11, t6\n",
            "\tli t6, -2400\n",
            "\tadd t6, fp, t6\n",
            "\tfsd ft11, 0(t6)\n",
            "\tli t6, 1069547520\n",
            "\tfmv.w.x ft11, t6\n",
            "\tfsw ft11, -16(fp)\n",
            "\tli t6, -4610560118520545280\n",
            "\tfmv.d.x ft11, t6\n",
            "\tli t6, -2400\n",
            "\tadd t6, fp, t6\n",
            "\tfsd ft11, 0(t6)\n",
            "\tadd sp, fp, 16\n",
            "\tld ra, 8(fp)\n",
            "\tld fp, 0(fp)\n",
            "\tret\n",
            ".type slot_copy, @function\n",
            ".size slot_copy, .-slot_copy\n",
        );
        assert_eq!(asm, expected_asm);

        let obj = run_clang_assemble("riscv64-unknown-linux-gnu", &asm);
        assert_elf64_riscv_object(&obj);
    }

    #[test]
    fn rv64_rejects_sext_offset_and_sext_thr() {
        let assert_unsupported = |err: CompileError, expected_feature: &str| match err {
            CompileError::UnsupportedTargetFeature { target, feature } => {
                assert_eq!(target, "rv64");
                assert_eq!(feature, expected_feature);
            }
            other => panic!("expected UnsupportedTargetFeature, got {other:?}"),
        };

        let run_single_ins = |kind: SymKind, offset: i64, op: Op| -> Result<String, CompileError> {
            let mut emit_ctx = EmitContext::new(TargetKind::Rv64);
            let sym = emit_ctx.interner.intern("ext_sym");
            let mut fn_ = make_fn("check_sym");
            let b0 = fn_.blks.push(Blk::new("start"));
            fn_.start = b0;
            let con = Ref::Con(fn_.new_con(Con::addr(Sym { kind, id: sym }, offset)));
            let ins = match op {
                Op::Copy => Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    Ref::Tmp(TmpId(u32::from(A0))),
                    con,
                    Ref::None,
                ),
                Op::Load => Ins::new(
                    Op::Load,
                    ValCls::Kl,
                    Ref::Tmp(TmpId(u32::from(A0))),
                    con,
                    Ref::None,
                ),
                Op::Call => Ins::new(Op::Call, ValCls::Kw, Ref::None, con, Ref::Call(0)),
                other => panic!("unexpected op {other:?}"),
            };
            fn_.blks[b0].ins = vec![ins];
            fn_.blks[b0].jmp = Jmp::new(JmpKind::Ret0, Ref::Call(0));
            let cfg = fillcfg(&mut fn_, None);
            let mut out = Vec::new();
            Rv64Elf.emit_fn(&fn_, &cfg, &mut emit_ctx, &mut out)?;
            Ok(String::from_utf8(out).unwrap())
        };

        assert_unsupported(
            run_single_ins(SymKind::Ext, 8, Op::Copy).unwrap_err(),
            "extern with offset is not supported",
        );
        assert_unsupported(
            run_single_ins(SymKind::Ext, -4, Op::Load).unwrap_err(),
            "extern with offset is not supported",
        );
        assert_unsupported(
            run_single_ins(SymKind::Ext, 4, Op::Call).unwrap_err(),
            "extern with offset is not supported",
        );
        assert_unsupported(
            run_single_ins(SymKind::ExtThr, 0, Op::Copy).unwrap_err(),
            "extern thread unavailable on rv64",
        );
        assert_unsupported(
            run_single_ins(SymKind::ExtThr, 0, Op::Load).unwrap_err(),
            "extern thread unavailable on rv64",
        );
        assert_unsupported(
            run_single_ins(SymKind::ExtThr, 0, Op::Call).unwrap_err(),
            "extern thread unavailable on rv64",
        );

        let ext_zero_asm = run_single_ins(SymKind::Ext, 0, Op::Copy).unwrap();
        assert_eq!(
            ext_zero_asm,
            concat!(
                ".text\n",
                "check_sym:\n",
                "\tsd fp, -16(sp)\n",
                "\tsd ra, -8(sp)\n",
                "\tadd fp, sp, -16\n",
                "\tadd sp, sp, -16\n",
                "\tlga a0, ext_sym\n",
                "\tadd sp, fp, 16\n",
                "\tld ra, 8(fp)\n",
                "\tld fp, 0(fp)\n",
                "\tret\n",
                ".type check_sym, @function\n",
                ".size check_sym, .-check_sym\n",
            )
        );
        assert_elf64_riscv_object(&run_clang_assemble(
            "riscv64-unknown-linux-gnu",
            &ext_zero_asm,
        ));

        let thr_asm = run_single_ins(SymKind::Thr, 0, Op::Copy).unwrap();
        assert_eq!(
            thr_asm,
            concat!(
                ".text\n",
                "check_sym:\n",
                "\tsd fp, -16(sp)\n",
                "\tsd ra, -8(sp)\n",
                "\tadd fp, sp, -16\n",
                "\tadd sp, sp, -16\n",
                "\tlui a0, %tprel_hi(ext_sym)\n",
                "\tadd a0, a0, tp, %tprel_add(ext_sym)\n",
                "\taddi a0, a0, %tprel_lo(ext_sym)\n",
                "\tadd sp, fp, 16\n",
                "\tld ra, 8(fp)\n",
                "\tld fp, 0(fp)\n",
                "\tret\n",
                ".type check_sym, @function\n",
                ".size check_sym, .-check_sym\n",
            )
        );
        assert_elf64_riscv_object(&run_clang_assemble("riscv64-unknown-linux-gnu", &thr_asm));
    }

    #[test]
    fn rv64_emit_assembles_with_clang_and_6_target_dispatch() {
        let all_kinds = [
            (
                TargetKind::Amd64Sysv,
                Target::Amd64Sysv(Amd64Sysv),
                "amd64_sysv",
                ".L",
                "",
                true,
                false,
                false,
            ),
            (
                TargetKind::Amd64Apple,
                Target::Amd64Apple(Amd64Apple),
                "amd64_apple",
                "L",
                "_",
                true,
                true,
                false,
            ),
            (
                TargetKind::Amd64Win,
                Target::Amd64Win(Amd64Win),
                "amd64_win",
                "L",
                "",
                true,
                false,
                true,
            ),
            (
                TargetKind::Arm64,
                Target::Arm64(Arm64Elf),
                "arm64",
                ".L",
                "",
                false,
                false,
                false,
            ),
            (
                TargetKind::Arm64Apple,
                Target::Arm64Apple(Arm64Apple),
                "arm64_apple",
                "L",
                "_",
                false,
                true,
                false,
            ),
            (
                TargetKind::Rv64,
                Target::Rv64(Rv64Elf),
                "rv64",
                ".L",
                "",
                false,
                false,
                false,
            ),
        ];
        all_kinds.into_iter().for_each(
            |(kind, expected, name, as_loc, as_sym, can_sel, is_apple, is_windows)| {
                let target = Target::from_kind(kind).unwrap();
                assert_eq!(target, expected);
                assert_eq!(target.kind(), kind);
                assert_eq!(target.name(), name);
                assert_eq!(target.as_loc(), as_loc);
                assert_eq!(target.as_sym(), as_sym);
                assert_eq!(target.can_sel(), can_sel);
                assert_eq!(target.is_apple(), is_apple);
                assert_eq!(target.is_windows(), is_windows);
            },
        );

        // Register geometry, op-imm table, and retregs/argregs checks.
        assert_eq!(RV64_REG_INFO.gpr0, T0);
        assert_eq!(RV64_REG_INFO.ngpr, NGPR);
        assert_eq!(RV64_REG_INFO.fpr0, FT0);
        assert_eq!(RV64_REG_INFO.nfpr, NFPR);
        assert_eq!(RV64_REG_INFO.rglob, RGLOB);
        assert_eq!(RV64_REG_INFO.nrglob, NRGLOB);
        assert_eq!(RV64_REG_INFO.rsave, &RV64_RSAVE);
        assert_eq!(RV64_REG_INFO.nrsave, [NGPS, NFPS]);
        assert_eq!(NGPR, 30);
        assert_eq!(NFPR, 31);
        assert_eq!(NRGLOB, 5);
        assert_eq!([NGPS, NFPS], [14, 19]);
        assert_eq!(NCLR, 23);
        assert_eq!(RV64_RCLOB.len(), 23);
        assert_eq!(S1, 15);
        assert_eq!(S11, 25);
        assert_eq!(FS0, 50);
        assert_eq!(FS11, 61);
        assert_eq!(FT10, 41);
        assert_eq!(T6, 62);
        assert_eq!(FT11, 63);
        assert_eq!(
            RGLOB,
            (1 << FP) | (1 << SP) | (1 << GP) | (1 << TP) | (1 << RA)
        );
        assert!(RV64_OP_IMM[Op::Add as usize]);
        assert!(!RV64_OP_IMM[Op::Sub as usize]);
        assert!(RV64_OP_IMM[Op::Csltl as usize]);
        assert!(RV64_OP_IMM[Op::Cultl as usize]);
        assert_eq!(
            Rv64Elf.ret_regs(Ref::Call((2 << 2) | 1)),
            ((1 << A0) | (1 << FA0) | (1 << FA1), [1, 2])
        );
        assert_eq!(
            Rv64Elf.arg_regs(Ref::Call((1 << 12) | (2 << 8) | (2 << 4))),
            (
                (1 << A0) | (1 << A1) | (1 << FA0) | (1 << FA1) | (1 << T5),
                [3, 2]
            )
        );

        // Static Alloc4/Alloc8/Alloc16 slot rounding, salign, MAX_ALLOC_BYTES boundary, overflow.
        let mut alloc_ctx = EmitContext::new(TargetKind::Rv64);
        let mut fn_alloc = make_fn("alloc_round");
        let ab0 = fn_alloc.blks.push(Blk::new("start"));
        fn_alloc.start = ab0;
        let s4 = fn_alloc.new_tmp(Some("s4"), Cls::Kl);
        let s8 = fn_alloc.new_tmp(Some("s8"), Cls::Kl);
        let s16 = fn_alloc.new_tmp(Some("s16"), Cls::Kl);
        let c5 = Ref::Con(fn_alloc.get_con(5));
        fn_alloc.blks[ab0].ins = vec![
            Ins::new(Op::Alloc16, ValCls::Kl, Ref::Tmp(s16), c5, Ref::None),
            Ins::new(Op::Alloc8, ValCls::Kl, Ref::Tmp(s8), c5, Ref::None),
            Ins::new(Op::Alloc4, ValCls::Kl, Ref::Tmp(s4), c5, Ref::None),
        ];
        fn_alloc.blks[ab0].jmp = Jmp::new(JmpKind::Ret0, Ref::Call(0));
        let acfg = fillcfg(&mut fn_alloc, None);
        let mut auses = filluse(&mut fn_alloc, &acfg);
        Rv64Elf
            .isel(&mut fn_alloc, &mut auses, &mut alloc_ctx, None)
            .unwrap();
        assert_eq!(fn_alloc.tmps[s4].slot, Some(0));
        assert_eq!(fn_alloc.tmps[s8].slot, Some(2));
        assert_eq!(fn_alloc.tmps[s16].slot, Some(4));
        assert_eq!(fn_alloc.slot, 8);
        assert_eq!(fn_alloc.salign, Align::ALIGN16);

        let mut fn_max = make_fn("alloc_max_valid");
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
        let mcfg = fillcfg(&mut fn_max, None);
        let mut muses = filluse(&mut fn_max, &mcfg);
        Rv64Elf
            .isel(&mut fn_max, &mut muses, &mut alloc_ctx, None)
            .unwrap();
        assert_eq!(fn_max.tmps[t_max].slot, Some(0));
        assert_eq!(fn_max.slot, (MAX_ALLOC_BYTES / 4) as i32);

        let mut fn_big = make_fn("alloc_big");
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
        let bcfg = fillcfg(&mut fn_big, None);
        let mut buses = filluse(&mut fn_big, &bcfg);
        match Rv64Elf
            .isel(&mut fn_big, &mut buses, &mut alloc_ctx, None)
            .unwrap_err()
        {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "alloc_big");
                assert_eq!(message, "invalid alloc size 2147483647");
            }
            other => panic!("expected InvalidInput for huge alloc, got {other:?}"),
        }

        // End-to-end RV64 compilation through the full pipeline and clang object assembly.
        let mut emit_ctx = EmitContext::new(TargetKind::Rv64);
        let helper_sym = emit_ctx.interner.intern("rv_helper");
        let mut types: IndexVec<TypId, Typ> = IndexVec::new();
        let ty_sl = Typ::compute_layout(
            "sl".into(),
            false,
            None,
            &[vec![(FieldKind::Single, 1), (FieldKind::Long, 1)]],
            &types,
            "synth.ssa",
            1,
            0..1,
        )
        .unwrap();
        let sl_id = types.push(ty_sl);

        let mut fn_ = make_fn("rv_synth");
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
            Ins::new(Op::Parc, ValCls::Kl, s_ptr, Ref::Type(sl_id), Ref::None),
            Ins::new(Op::Rem, ValCls::Kw, r_rem, a, b),
            Ins::new(Op::Add, ValCls::Kw, r_add, r_rem, b),
            Ins::new(Op::Ceqw, ValCls::Kw, r_cmp, r_add, c_zero),
        ];
        fn_.blks[b_start].jmp = Jmp::new(JmpKind::Jnz, r_cmp);
        fn_.blks[b_start].s1 = Some(b_trap);
        fn_.blks[b_start].s2 = Some(b_ok);

        fn_.blks[b_trap].jmp = Jmp::new(JmpKind::Hlt, Ref::None);

        fn_.blks[b_ok].ins = vec![
            Ins::new(Op::Argc, ValCls::Kl, Ref::None, Ref::Type(sl_id), s_ptr),
            Ins::new(Op::Argv, ValCls::Kw, Ref::None, Ref::None, Ref::None),
            Ins::new(Op::Arg, ValCls::Kd, Ref::None, c_f, Ref::None),
            Ins::new(Op::Call, ValCls::Kd, r_call, c_helper, Ref::None),
            Ins::new(Op::Add, ValCls::Kd, r_fadd, r_call, c_f),
            Ins::new(Op::Dtosi, ValCls::Kw, r_conv, r_fadd, Ref::None),
            Ins::new(Op::Add, ValCls::Kw, r_out, r_conv, r_add),
        ];
        fn_.blks[b_ok].jmp = Jmp::new(JmpKind::Retw, r_out);

        let target = Target::from_kind(TargetKind::Rv64).unwrap();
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
        let mut live = filllive(&fn_, &cfg, &target, None);
        let mut loops = fillloop(&fn_, &cfg);
        fillcost(&mut fn_, &cfg, &loops, &mut live, None);
        let reg_live = spill(&mut fn_, &cfg, live, &loops, &target, None).unwrap();
        rega(&mut fn_, &cfg, &mut loops, reg_live, &target, None).unwrap();
        let cfg = fillcfg(&mut fn_, Some(&loops));
        simpljmp(&mut fn_, &cfg, &mut loops);
        let cfg = fillcfg(&mut fn_, Some(&loops));

        let mut asm = Vec::new();
        target.emit_fn(&fn_, &cfg, &mut emit_ctx, &mut asm).unwrap();
        target.emit_fin(&mut emit_ctx, &mut asm).unwrap();
        assert_eq!(emit_ctx.bb_id_base, fn_.rpo.len() as u32);
        let asm_str = String::from_utf8(asm).unwrap();

        let obj = run_clang_assemble("riscv64-unknown-linux-gnu", &asm_str);
        assert_elf64_riscv_object(&obj);
    }

    #[test]
    fn rv64_abi_vararg_cptr_dummy_copy_and_kw_stack_ext() {
        let mut types: IndexVec<TypId, Typ> = IndexVec::new();
        let ty_big = Typ::compute_layout(
            "big".into(),
            false,
            None,
            &[vec![(FieldKind::Long, 3)]],
            &types,
            "abi.ssa",
            1,
            0..1,
        )
        .unwrap();
        let big_id = types.push(ty_big);

        let mut emit_ctx = EmitContext::new(TargetKind::Rv64);
        let mut fn_va = make_fn("va_callee");
        fn_va.vararg = true;
        let b0 = fn_va.blks.push(Blk::new("start"));
        fn_va.start = b0;
        let p0 = Ref::Tmp(fn_va.new_tmp(Some("n"), Cls::Kw));
        let ap = Ref::Tmp(fn_va.new_tmp(Some("ap"), Cls::Kl));
        let v = Ref::Tmp(fn_va.new_tmp(Some("v"), Cls::Kl));
        let c8 = Ref::Con(fn_va.get_con(8));
        fn_va.blks[b0].ins = vec![
            Ins::new(Op::Par, ValCls::Kw, p0, Ref::None, Ref::None),
            Ins::new(Op::Alloc8, ValCls::Kl, ap, c8, Ref::None),
            Ins::new(Op::Vastart, ValCls::Kw, Ref::None, ap, Ref::None),
            Ins::new(Op::Vaarg, ValCls::Kl, v, ap, Ref::None),
        ];
        fn_va.blks[b0].jmp = Jmp::new(JmpKind::Retl, v);

        Rv64Elf.abi0(&mut fn_va, None).unwrap();
        let cfg = fillcfg(&mut fn_va, None);
        let _ = filluse(&mut fn_va, &cfg);
        Rv64Elf.abi1(&mut fn_va, &types, None, None).unwrap();

        let addr_slots: Vec<Ref> = fn_va.blks[b0]
            .ins
            .iter()
            .filter(|ins| ins.op == Op::Addr)
            .map(|ins| ins.arg[0])
            .collect();
        assert_eq!(addr_slots, vec![Ref::Slot(-3)]);

        simpl(&mut fn_va);
        let cfg = fillcfg(&mut fn_va, None);
        let mut uses = filluse(&mut fn_va, &cfg);
        Rv64Elf
            .isel(&mut fn_va, &mut uses, &mut emit_ctx, None)
            .unwrap();
        let cfg = fillcfg(&mut fn_va, None);
        let mut live = filllive(&fn_va, &cfg, &Rv64Elf, None);
        let mut loops = fillloop(&fn_va, &cfg);
        fillcost(&mut fn_va, &cfg, &loops, &mut live, None);
        let reg_live = spill(&mut fn_va, &cfg, live, &loops, &Rv64Elf, None).unwrap();
        rega(&mut fn_va, &cfg, &mut loops, reg_live, &Rv64Elf, None).unwrap();
        let cfg = fillcfg(&mut fn_va, Some(&loops));
        simpljmp(&mut fn_va, &cfg, &mut loops);
        let cfg = fillcfg(&mut fn_va, Some(&loops));
        let mut out = Vec::new();
        Rv64Elf
            .emit_fn(&fn_va, &cfg, &mut emit_ctx, &mut out)
            .unwrap();
        let va_asm = String::from_utf8(out).unwrap();
        assert_eq!(
            va_asm,
            concat!(
                ".text\n",
                "va_callee:\n",
                "\tadd sp, sp, -64\n",
                "\tsd a0, 0(sp)\n",
                "\tsd a1, 8(sp)\n",
                "\tsd a2, 16(sp)\n",
                "\tsd a3, 24(sp)\n",
                "\tsd a4, 32(sp)\n",
                "\tsd a5, 40(sp)\n",
                "\tsd a6, 48(sp)\n",
                "\tsd a7, 56(sp)\n",
                "\tsd fp, -16(sp)\n",
                "\tsd ra, -8(sp)\n",
                "\tadd fp, sp, -16\n",
                "\tadd sp, sp, -32\n",
                "\tadd t0, fp, 24\n",
                "\tsd t0, -8(fp)\n",
                "\tld t0, -8(fp)\n",
                "\tld a0, 0(t0)\n",
                "\tadd t0, t0, 8\n",
                "\tsd t0, -8(fp)\n",
                "\tadd sp, fp, 80\n",
                "\tld ra, 8(fp)\n",
                "\tld fp, 0(fp)\n",
                "\tret\n",
                ".type va_callee, @function\n",
                ".size va_callee, .-va_callee\n",
            )
        );
        assert_elf64_riscv_object(&run_clang_assemble("riscv64-unknown-linux-gnu", &va_asm));

        let mut fn_call = make_fn("cptr_and_stk_kw");
        let cb0 = fn_call.blks.push(Blk::new("start"));
        fn_call.start = cb0;
        let ret_s = Ref::Tmp(fn_call.new_tmp(Some("ret"), Cls::Kl));
        let kw_arg = Ref::Tmp(fn_call.new_tmp(Some("kw"), Cls::Kw));
        let callee_sym = emit_ctx.interner.intern("big_callee");
        let callee = Ref::Con(fn_call.new_con(Con::addr(
            Sym {
                kind: SymKind::Glo,
                id: callee_sym,
            },
            0,
        )));
        let mut ins = vec![Ins::new(Op::Par, ValCls::Kw, kw_arg, Ref::None, Ref::None)];
        // A0 carries the hidden return pointer, so remaining integer args fill A1..A7 and kw_arg spills.
        (0..7).for_each(|_| {
            ins.push(Ins::new(
                Op::Arg,
                ValCls::Kl,
                Ref::None,
                Ref::CON_Z,
                Ref::None,
            ));
        });
        ins.push(Ins::new(Op::Arg, ValCls::Kw, Ref::None, kw_arg, Ref::None));
        ins.push(Ins::new(
            Op::Call,
            ValCls::Kl,
            ret_s,
            callee,
            Ref::Type(big_id),
        ));
        fn_call.blks[cb0].ins = ins;
        fn_call.blks[cb0].jmp = Jmp::new(JmpKind::Ret0, Ref::None);

        let _ = fillcfg(&mut fn_call, None);
        Rv64Elf.abi1(&mut fn_call, &types, None, None).unwrap();

        let call_pos = fn_call.blks[cb0]
            .ins
            .iter()
            .position(|i| i.op == Op::Call)
            .unwrap();
        assert_eq!(
            fn_call.blks[cb0].ins[call_pos + 1],
            Ins::new(
                Op::Copy,
                ValCls::Kw,
                Ref::None,
                Ref::Tmp(TmpId(u32::from(A0))),
                Ref::None,
            )
        );
        let extsw_args: Vec<Ref> = fn_call.blks[cb0]
            .ins
            .iter()
            .filter(|i| i.op == Op::Extsw)
            .map(|i| i.arg[0])
            .collect();
        assert_eq!(extsw_args, vec![kw_arg]);
    }

    #[test]
    fn rv64_isel_kl_in_kw_extsw_cmps_and_dynalloc() {
        let mut emit_ctx = EmitContext::new(TargetKind::Rv64);
        let mut fn_ = make_fn("isel_features");
        let b0 = fn_.blks.push(Blk::new("start"));
        fn_.start = b0;

        let p_l = Ref::Tmp(fn_.new_tmp(Some("pl"), Cls::Kl));
        let p_w = Ref::Tmp(fn_.new_tmp(Some("pw"), Cls::Kw));
        let p_s = Ref::Tmp(fn_.new_tmp(Some("ps"), Cls::Ks));
        let p_d = Ref::Tmp(fn_.new_tmp(Some("pd"), Cls::Kd));
        let t_add = Ref::Tmp(fn_.new_tmp(Some("add"), Cls::Kw));
        let t_ne = Ref::Tmp(fn_.new_tmp(Some("ne"), Cls::Kw));
        let t_sge = Ref::Tmp(fn_.new_tmp(Some("sge"), Cls::Kw));
        let t_ugt = Ref::Tmp(fn_.new_tmp(Some("ugt"), Cls::Kw));
        let t_fne = Ref::Tmp(fn_.new_tmp(Some("fne"), Cls::Kw));
        let t_fuo = Ref::Tmp(fn_.new_tmp(Some("fuo"), Cls::Kw));
        let t_dyn = Ref::Tmp(fn_.new_tmp(Some("dyn"), Cls::Kl));
        let t_sum1 = Ref::Tmp(fn_.new_tmp(Some("s1"), Cls::Kw));
        let t_sum2 = Ref::Tmp(fn_.new_tmp(Some("s2"), Cls::Kw));
        let t_sum3 = Ref::Tmp(fn_.new_tmp(Some("s3"), Cls::Kw));
        let t_sum4 = Ref::Tmp(fn_.new_tmp(Some("s4"), Cls::Kw));
        let t_sum5 = Ref::Tmp(fn_.new_tmp(Some("s5"), Cls::Kw));

        fn_.blks[b0].ins = vec![
            Ins::new(Op::Par, ValCls::Kl, p_l, Ref::None, Ref::None),
            Ins::new(Op::Par, ValCls::Kw, p_w, Ref::None, Ref::None),
            Ins::new(Op::Par, ValCls::Ks, p_s, Ref::None, Ref::None),
            Ins::new(Op::Par, ValCls::Kd, p_d, Ref::None, Ref::None),
            Ins::new(Op::Add, ValCls::Kw, t_add, p_l, p_w),
            Ins::new(Op::Cnew, ValCls::Kw, t_ne, t_add, p_w),
            Ins::new(Op::Csgew, ValCls::Kw, t_sge, t_add, p_w),
            Ins::new(Op::Cugtl, ValCls::Kw, t_ugt, p_l, Ref::CON_Z),
            Ins::new(Op::Cned, ValCls::Kw, t_fne, p_d, p_d),
            Ins::new(Op::Cuos, ValCls::Kw, t_fuo, p_s, p_s),
            Ins::new(Op::Alloc16, ValCls::Kl, t_dyn, p_l, Ref::None),
            Ins::new(Op::Storew, ValCls::Kw, Ref::None, t_add, t_dyn),
            Ins::new(Op::Add, ValCls::Kw, t_sum1, t_ne, t_sge),
            Ins::new(Op::Add, ValCls::Kw, t_sum2, t_sum1, t_ugt),
            Ins::new(Op::Add, ValCls::Kw, t_sum3, t_sum2, t_fne),
            Ins::new(Op::Add, ValCls::Kw, t_sum4, t_sum3, t_fuo),
            Ins::new(Op::Add, ValCls::Kw, t_sum5, t_sum4, t_add),
        ];
        fn_.blks[b0].jmp = Jmp::new(JmpKind::Retw, t_sum5);

        let types: IndexVec<TypId, Typ> = IndexVec::new();
        Rv64Elf.abi0(&mut fn_, None).unwrap();
        let cfg = fillcfg(&mut fn_, None);
        let _ = filluse(&mut fn_, &cfg);
        Rv64Elf.abi1(&mut fn_, &types, None, None).unwrap();
        simpl(&mut fn_);
        let cfg = fillcfg(&mut fn_, None);
        let mut uses = filluse(&mut fn_, &cfg);
        Rv64Elf
            .isel(&mut fn_, &mut uses, &mut emit_ctx, None)
            .unwrap();

        assert!(fn_.dynalloc);
        let selected_ops: Vec<Op> = fn_.blks[b0].ins.iter().map(|i| i.op).collect();
        assert_eq!(
            selected_ops,
            vec![
                Op::Copy,
                Op::Copy,
                Op::Copy,
                Op::Copy,
                Op::Extsw,
                Op::Add,
                Op::Xor,
                Op::Rnez,
                Op::Csltl,
                Op::Xor,
                Op::Copy,
                Op::Cultl,
                Op::Ceqd,
                Op::Xor,
                Op::Ceqs,
                Op::Ceqs,
                Op::And,
                Op::Xor,
                Op::Add,
                Op::And,
                Op::Salloc,
                Op::Storew,
                Op::Add,
                Op::Add,
                Op::Add,
                Op::Add,
                Op::Add,
                Op::Copy,
            ]
        );

        let cfg = fillcfg(&mut fn_, None);
        let mut live = filllive(&fn_, &cfg, &Rv64Elf, None);
        let mut loops = fillloop(&fn_, &cfg);
        fillcost(&mut fn_, &cfg, &loops, &mut live, None);
        let reg_live = spill(&mut fn_, &cfg, live, &loops, &Rv64Elf, None).unwrap();
        rega(&mut fn_, &cfg, &mut loops, reg_live, &Rv64Elf, None).unwrap();
        let cfg = fillcfg(&mut fn_, Some(&loops));
        simpljmp(&mut fn_, &cfg, &mut loops);
        let cfg = fillcfg(&mut fn_, Some(&loops));

        let mut out = Vec::new();
        Rv64Elf
            .emit_fn(&fn_, &cfg, &mut emit_ctx, &mut out)
            .unwrap();
        Rv64Elf.emit_fin(&mut emit_ctx, &mut out).unwrap();
        let asm = String::from_utf8(out).unwrap();
        assert_eq!(
            asm,
            concat!(
                ".text\n",
                "isel_features:\n",
                "\tsd fp, -16(sp)\n",
                "\tsd ra, -8(sp)\n",
                "\tadd fp, sp, -16\n",
                "\tadd sp, sp, -16\n",
                "\tsext.w t0, a0\n",
                "\taddw t1, t0, a1\n",
                "\txor t0, t1, a1\n",
                "\tsnez t0, t0\n",
                "\tslt t2, t1, a1\n",
                "\txor t5, t2, 1\n",
                "\tli t2, 0\n",
                "\tsltu t4, t2, a0\n",
                "\tfeq.d t2, fa1, fa1\n",
                "\txor t3, t2, 1\n",
                "\tfeq.s a1, fa0, fa0\n",
                "\tfeq.s t2, fa0, fa0\n",
                "\tand t2, t2, a1\n",
                "\txor t2, t2, 1\n",
                "\tadd a0, a0, 15\n",
                "\tand a0, a0, -16\n",
                "\tsub sp, sp, a0\n",
                "\tmv a0, sp\n",
                "\tsw t1, 0(a0)\n",
                "\taddw t0, t0, t5\n",
                "\taddw t0, t0, t4\n",
                "\taddw t0, t0, t3\n",
                "\taddw t0, t0, t2\n",
                "\taddw a0, t0, t1\n",
                "\tadd sp, fp, -0\n",
                "\tadd sp, fp, 16\n",
                "\tld ra, 8(fp)\n",
                "\tld fp, 0(fp)\n",
                "\tret\n",
                ".type isel_features, @function\n",
                ".size isel_features, .-isel_features\n",
                ".section .note.GNU-stack,\"\",@progbits\n",
            )
        );
        assert_elf64_riscv_object(&run_clang_assemble("riscv64-unknown-linux-gnu", &asm));
    }

    #[test]
    fn rv64_nested_dark_type_disqualifies_fpstruct() {
        let mut types: IndexVec<TypId, Typ> = IndexVec::new();
        let d_id = types.push(Typ::dark("d".into(), Align::ALIGN4, 4));
        let ty_s = Typ::compute_layout(
            "s".into(),
            false,
            None,
            &[vec![(FieldKind::Single, 1), (FieldKind::Typ(d_id), 1)]],
            &types,
            "nested_dark.ssa",
            1,
            0..1,
        )
        .unwrap();
        let s_id = types.push(ty_s);

        let classified = typclass(&types[s_id], &types, true, 0, 0).unwrap();
        assert_eq!(
            classified,
            Class {
                class: 0,
                ty_size: 8,
                ty_align: Align::ALIGN4,
                reg: [A0, 0],
                cls: [ValCls::Kl, ValCls::Kw],
                off: [0, 0],
                ngp: 1,
                nfp: 0,
                nreg: 1,
            }
        );

        let ins = vec![Ins::new(
            Op::Argc,
            ValCls::Kl,
            Ref::None,
            Ref::Type(s_id),
            Ref::CON_Z,
        )];
        let (cty, classes) = argsclass(&ins, &types, false).unwrap();
        assert_eq!(cty, 1 << 4);
        assert_eq!(classes, vec![classified]);
    }

    #[test]
    fn rv64_emit_exact_ebreak_and_dynalloc_epilogue() {
        let mut emit_ctx = EmitContext::new(TargetKind::Rv64);
        let mut fn_ = make_fn("dyn_or_trap");
        let b_start = fn_.blks.push(Blk::new("start"));
        let b_ok = fn_.blks.push(Blk::new("ok"));
        let b_trap = fn_.blks.push(Blk::new("trap"));
        fn_.start = b_start;

        let p_n = Ref::Tmp(fn_.new_tmp(Some("n"), Cls::Kl));
        let st = Ref::Tmp(fn_.new_tmp(Some("st"), Cls::Kl));
        let dyn_p = Ref::Tmp(fn_.new_tmp(Some("dyn"), Cls::Kl));
        let c8 = Ref::Con(fn_.get_con(8));

        fn_.blks[b_start].ins = vec![
            Ins::new(Op::Par, ValCls::Kl, p_n, Ref::None, Ref::None),
            Ins::new(Op::Alloc8, ValCls::Kl, st, c8, Ref::None),
            Ins::new(Op::Storel, ValCls::Kw, Ref::None, p_n, st),
        ];
        fn_.blks[b_start].jmp = Jmp::new(JmpKind::Jnz, p_n);
        fn_.blks[b_start].s1 = Some(b_ok);
        fn_.blks[b_start].s2 = Some(b_trap);

        fn_.blks[b_ok].ins = vec![
            Ins::new(Op::Alloc16, ValCls::Kl, dyn_p, p_n, Ref::None),
            Ins::new(Op::Storel, ValCls::Kw, Ref::None, p_n, dyn_p),
        ];
        fn_.blks[b_ok].jmp = Jmp::new(JmpKind::Retl, dyn_p);

        fn_.blks[b_trap].jmp = Jmp::new(JmpKind::Hlt, Ref::None);

        let types: IndexVec<TypId, Typ> = IndexVec::new();
        Rv64Elf.abi0(&mut fn_, None).unwrap();
        let cfg = fillcfg(&mut fn_, None);
        let _ = filluse(&mut fn_, &cfg);
        Rv64Elf.abi1(&mut fn_, &types, None, None).unwrap();
        simpl(&mut fn_);
        let cfg = fillcfg(&mut fn_, None);
        let mut uses = filluse(&mut fn_, &cfg);
        Rv64Elf
            .isel(&mut fn_, &mut uses, &mut emit_ctx, None)
            .unwrap();
        assert!(fn_.dynalloc);
        let cfg = fillcfg(&mut fn_, None);
        let mut live = filllive(&fn_, &cfg, &Rv64Elf, None);
        let mut loops = fillloop(&fn_, &cfg);
        fillcost(&mut fn_, &cfg, &loops, &mut live, None);
        let reg_live = spill(&mut fn_, &cfg, live, &loops, &Rv64Elf, None).unwrap();
        rega(&mut fn_, &cfg, &mut loops, reg_live, &Rv64Elf, None).unwrap();
        let cfg = fillcfg(&mut fn_, Some(&loops));
        simpljmp(&mut fn_, &cfg, &mut loops);
        let cfg = fillcfg(&mut fn_, Some(&loops));

        let mut out = Vec::new();
        Rv64Elf
            .emit_fn(&fn_, &cfg, &mut emit_ctx, &mut out)
            .unwrap();
        Rv64Elf.emit_fin(&mut emit_ctx, &mut out).unwrap();
        let asm = String::from_utf8(out).unwrap();
        assert_eq!(
            asm,
            concat!(
                ".text\n",
                "dyn_or_trap:\n",
                "\tsd fp, -16(sp)\n",
                "\tsd ra, -8(sp)\n",
                "\tadd fp, sp, -16\n",
                "\tadd sp, sp, -32\n",
                "\tmv t0, a0\n",
                "\tsd t0, -8(fp)\n",
                "\tsext.w t1, t0\n",
                "\tbnez t1, .L2\n",
                "\tebreak\n",
                ".L2:\n",
                "\tadd t1, t0, 15\n",
                "\tand t1, t1, -16\n",
                "\tsub sp, sp, t1\n",
                "\tmv a0, sp\n",
                "\tsd t0, 0(a0)\n",
                "\tadd sp, fp, -16\n",
                "\tadd sp, fp, 16\n",
                "\tld ra, 8(fp)\n",
                "\tld fp, 0(fp)\n",
                "\tret\n",
                ".type dyn_or_trap, @function\n",
                ".size dyn_or_trap, .-dyn_or_trap\n",
                ".section .note.GNU-stack,\"\",@progbits\n",
            )
        );
        assert_elf64_riscv_object(&run_clang_assemble("riscv64-unknown-linux-gnu", &asm));
    }
}
