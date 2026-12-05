//! AMD64 (`amd64_sysv`, `amd64_apple`, `amd64_win`) backend.

pub mod addr_match;
pub mod emit;
pub mod isel;
pub mod reg;
pub mod sysv;
pub mod winabi;

use std::io::Write;

use qbe_ir::{
    CfgInfo, CompileError, DebugCtx, DebugSink, EmitContext, Fn, IndexVec, LoopInfo, Op, Ref,
    RegInfo, TargetKind, TargetSpec, Typ, TypId, UseInfo,
};

use crate::amd64::emit::amd64_emit_fn;
use crate::amd64::isel::amd64_isel;
use crate::amd64::reg::{AMD64_SYSV_REG_INFO, AMD64_WIN_REG_INFO, amd64_memargs};
use crate::amd64::sysv::{amd64_sysv_argregs, amd64_sysv_retregs};
use crate::amd64::winabi::{amd64_winabi_argregs, amd64_winabi_retregs};
use crate::backend::TargetBackend;

/// AMD64 System V ELF target descriptor (`amd64_sysv`).
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, Default)]
pub struct Amd64Sysv;

/// AMD64 Apple Mach-O target descriptor (`amd64_apple`).
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, Default)]
pub struct Amd64Apple;

/// AMD64 Windows x64 PE/COFF target descriptor (`amd64_win`).
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, Default)]
pub struct Amd64Win;

impl TargetSpec for Amd64Sysv {
    fn kind(&self) -> TargetKind {
        TargetKind::Amd64Sysv
    }

    fn name(&self) -> &'static str {
        "amd64_sysv"
    }

    fn reg_info(&self) -> RegInfo {
        AMD64_SYSV_REG_INFO
    }

    fn ret_regs(&self, call_ref: Ref) -> (u64, [u8; 2]) {
        amd64_sysv_retregs(call_ref)
    }

    fn arg_regs(&self, call_ref: Ref) -> (u64, [u8; 2]) {
        amd64_sysv_argregs(call_ref)
    }

    fn mem_args(&self, op: Op) -> u8 {
        amd64_memargs(op)
    }

    fn can_sel(&self) -> bool {
        true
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

impl TargetBackend for Amd64Sysv {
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
        sysv::abi1(fn_, types, loop_info, dbg)
    }

    fn isel(
        &self,
        fn_: &mut Fn,
        use_info: &mut UseInfo,
        emit_ctx: &mut EmitContext,
        dbg: Option<&mut DebugSink<'_>>,
    ) -> Result<(), CompileError> {
        amd64_isel(fn_, use_info, emit_ctx, false, dbg)
    }

    fn emit_fn(
        &self,
        fn_: &Fn,
        cfg: &CfgInfo,
        emit_ctx: &mut EmitContext,
        out: &mut dyn Write,
    ) -> Result<(), CompileError> {
        amd64_emit_fn(
            fn_,
            cfg,
            emit_ctx,
            false,
            false,
            self.as_loc(),
            self.as_sym(),
            out,
        )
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

impl TargetSpec for Amd64Apple {
    fn kind(&self) -> TargetKind {
        TargetKind::Amd64Apple
    }

    fn name(&self) -> &'static str {
        "amd64_apple"
    }

    fn reg_info(&self) -> RegInfo {
        AMD64_SYSV_REG_INFO
    }

    fn ret_regs(&self, call_ref: Ref) -> (u64, [u8; 2]) {
        amd64_sysv_retregs(call_ref)
    }

    fn arg_regs(&self, call_ref: Ref) -> (u64, [u8; 2]) {
        amd64_sysv_argregs(call_ref)
    }

    fn mem_args(&self, op: Op) -> u8 {
        amd64_memargs(op)
    }

    fn can_sel(&self) -> bool {
        true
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

impl TargetBackend for Amd64Apple {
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
        sysv::abi1(fn_, types, loop_info, dbg)
    }

    fn isel(
        &self,
        fn_: &mut Fn,
        use_info: &mut UseInfo,
        emit_ctx: &mut EmitContext,
        dbg: Option<&mut DebugSink<'_>>,
    ) -> Result<(), CompileError> {
        amd64_isel(fn_, use_info, emit_ctx, true, dbg)
    }

    fn emit_fn(
        &self,
        fn_: &Fn,
        cfg: &CfgInfo,
        emit_ctx: &mut EmitContext,
        out: &mut dyn Write,
    ) -> Result<(), CompileError> {
        amd64_emit_fn(
            fn_,
            cfg,
            emit_ctx,
            true,
            false,
            self.as_loc(),
            self.as_sym(),
            out,
        )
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

impl TargetSpec for Amd64Win {
    fn kind(&self) -> TargetKind {
        TargetKind::Amd64Win
    }

    fn name(&self) -> &'static str {
        "amd64_win"
    }

    fn reg_info(&self) -> RegInfo {
        AMD64_WIN_REG_INFO
    }

    fn ret_regs(&self, call_ref: Ref) -> (u64, [u8; 2]) {
        amd64_winabi_retregs(call_ref)
    }

    fn arg_regs(&self, call_ref: Ref) -> (u64, [u8; 2]) {
        amd64_winabi_argregs(call_ref)
    }

    fn mem_args(&self, op: Op) -> u8 {
        amd64_memargs(op)
    }

    fn can_sel(&self) -> bool {
        true
    }

    fn is_apple(&self) -> bool {
        false
    }

    fn is_windows(&self) -> bool {
        true
    }

    fn as_loc(&self) -> &'static str {
        "L"
    }

    fn as_sym(&self) -> &'static str {
        ""
    }
}

impl TargetBackend for Amd64Win {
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
        winabi::abi1(fn_, types, loop_info, dbg)
    }

    fn isel(
        &self,
        fn_: &mut Fn,
        use_info: &mut UseInfo,
        emit_ctx: &mut EmitContext,
        dbg: Option<&mut DebugSink<'_>>,
    ) -> Result<(), CompileError> {
        amd64_isel(fn_, use_info, emit_ctx, false, dbg)
    }

    fn emit_fn(
        &self,
        fn_: &Fn,
        cfg: &CfgInfo,
        emit_ctx: &mut EmitContext,
        out: &mut dyn Write,
    ) -> Result<(), CompileError> {
        amd64_emit_fn(
            fn_,
            cfg,
            emit_ctx,
            false,
            true,
            self.as_loc(),
            self.as_sym(),
            out,
        )
    }

    fn emit_fin(
        &self,
        emit_ctx: &mut EmitContext,
        out: &mut dyn Write,
    ) -> Result<(), CompileError> {
        emit_ctx.pe_emit_fin(out)?;
        Ok(())
    }
}

#[cfg(test)]
mod abi {
    use std::io::Write;

    use qbe_ir::{
        Align, Amd64OpInfo, Blk, Cls, CompileError, Con, DebugCtx, DebugFlags, FieldKind, Fn,
        IndexVec, Ins, Jmp, JmpKind, Lnk, LoopInfo, Op, Phi, Ref, RegInfo, StringInterner, Sym,
        SymKind, TargetKind, TargetSpec, TmpId, Typ, TypId, ValCls, print_fn,
    };

    use crate::amd64::reg::{
        AMD64_OP_TABLE, AMD64_SYSV_RCLOB, AMD64_SYSV_RSAVE, AMD64_WINABI_RCLOB, AMD64_WINABI_RSAVE,
        NFPR, NGPR, NRGLOB, R8, R9, R10, R11, R12, R13, R14, R15, RAX, RBP, RBX, RCX, RDI, RDX,
        RGLOB, RSI, RSP, XMM0, XMM1, XMM2, XMM3, XMM4, XMM5, XMM6, XMM7, XMM8, XMM9, XMM10, XMM11,
        XMM12, XMM13, XMM14,
    };
    use crate::amd64::sysv::{self, AClass, typclass};
    use crate::amd64::winabi;
    use crate::amd64::{Amd64Apple, Amd64Sysv, Amd64Win};

    fn make_fn(name: &str, target: &impl TargetSpec) -> Fn {
        let mut fn_ = Fn::new(name, Lnk::default());
        fn_.bind_target_regs(target.reg_info());
        fn_
    }

    #[test]
    fn amd64_win_retregs_and_argregs_bugfixes() {
        assert_eq!(Amd64Win.ret_regs(Ref::Call(0)), (0, [0, 0]));
        assert_eq!(Amd64Win.ret_regs(Ref::Call(1)), (1u64 << RAX, [1, 0]));
        assert_eq!(Amd64Win.ret_regs(Ref::Call(2)), (1u64 << XMM0, [0, 1]));
        assert_eq!(
            Amd64Win.ret_regs(Ref::Call(3)),
            ((1u64 << RAX) | (1u64 << XMM0), [1, 1])
        );

        assert_eq!(Amd64Win.arg_regs(Ref::Call(0)), (0, [0, 0]));
        assert_eq!(Amd64Win.arg_regs(Ref::Call(1 << 12)), (1u64 << RAX, [1, 0]));
        assert_eq!(
            Amd64Win.arg_regs(Ref::Call((0b0101 << 4) | (0b1010 << 8) | (1 << 12))),
            (
                (1u64 << RCX) | (1u64 << R8) | (1u64 << XMM1) | (1u64 << XMM3) | (1u64 << RAX),
                [3, 2],
            )
        );

        assert_eq!(Amd64Sysv.ret_regs(Ref::Call(0)), (0, [0, 0]));
        assert_eq!(
            Amd64Sysv.ret_regs(Ref::Call(2 | (2 << 2))),
            (
                (1u64 << RAX) | (1u64 << RDX) | (1u64 << XMM0) | (1u64 << XMM1),
                [2, 2],
            )
        );
        assert_eq!(
            Amd64Apple.arg_regs(Ref::Call((6 << 4) | (2 << 8) | (1 << 12))),
            (
                (1u64 << RDI)
                    | (1u64 << RSI)
                    | (1u64 << RDX)
                    | (1u64 << RCX)
                    | (1u64 << R8)
                    | (1u64 << R9)
                    | (1u64 << XMM0)
                    | (1u64 << XMM1)
                    | (1u64 << RAX),
                [7, 2],
            )
        );
    }

    #[test]
    fn amd64_sysv_align_gt_16_rejected() {
        let mut types: IndexVec<TypId, Typ> = IndexVec::new();
        let align32 = Align::from_log2(5).unwrap();
        let dark32 = Typ::dark("over_dark".into(), align32, 32);
        let err = typclass(&dark32, &types).unwrap_err();
        match err {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "amd64_sysv");
                assert_eq!(message, "sysv abi requires alignments of 16 or less");
            }
            other => panic!("expected InvalidInput, got {other:?}"),
        }

        let struct32 = Typ::compute_layout(
            "over_struct".into(),
            false,
            Some(align32),
            &[vec![(FieldKind::Long, 4)]],
            &types,
            "test.ssa",
            1,
            0..1,
        )
        .unwrap();
        let tid32 = types.push(struct32);

        let mut fn_par = make_fn("bad_par", &Amd64Sysv);
        let b0 = fn_par.blks.push(Blk::new("start"));
        fn_par.start = b0;
        fn_par.rpo = vec![b0];
        let p = Ref::Tmp(fn_par.new_tmp(Some("p"), Cls::Kl));
        fn_par.blks[b0].ins = vec![Ins::new(
            Op::Parc,
            ValCls::Kl,
            p,
            Ref::Type(tid32),
            Ref::None,
        )];
        fn_par.blks[b0].jmp = Jmp::new(JmpKind::Ret0, Ref::None);

        let par_err = sysv::abi1(&mut fn_par, &types, None, None).unwrap_err();
        match par_err {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "amd64_sysv");
                assert_eq!(message, "sysv abi requires alignments of 16 or less");
            }
            other => panic!("expected InvalidInput, got {other:?}"),
        }

        let mut fn_call = make_fn("bad_call", &Amd64Sysv);
        let cb0 = fn_call.blks.push(Blk::new("start"));
        fn_call.start = cb0;
        fn_call.rpo = vec![cb0];
        let mut interner = StringInterner::new();
        let callee_sym = interner.intern("callee");
        let callee = Ref::Con(fn_call.new_con(Con::addr(
            Sym {
                kind: SymKind::Glo,
                id: callee_sym,
            },
            0,
        )));
        let ptr = Ref::Tmp(fn_call.new_tmp(Some("ptr"), Cls::Kl));
        fn_call.blks[cb0].ins = vec![
            Ins::new(Op::Argc, ValCls::Kl, Ref::None, Ref::Type(tid32), ptr),
            Ins::new(Op::Call, ValCls::Kw, Ref::None, callee, Ref::None),
        ];
        fn_call.blks[cb0].jmp = Jmp::new(JmpKind::Ret0, Ref::None);

        let call_err = sysv::abi1(&mut fn_call, &types, None, None).unwrap_err();
        match call_err {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "amd64_sysv");
                assert_eq!(message, "sysv abi requires alignments of 16 or less");
            }
            other => panic!("expected InvalidInput, got {other:?}"),
        }

        let align16_ty = Typ::dark("ok16".into(), Align::ALIGN16, 16);
        assert_eq!(
            typclass(&align16_ty, &types).unwrap(),
            AClass {
                ty_size: 16,
                inmem: 1,
                align: Align::ALIGN16,
                size: 16,
                cls: [Cls::Kx, Cls::Kx],
                refs: [Ref::None, Ref::None],
            }
        );
    }

    #[test]
    fn amd64_sysv_dark_ssa_zero_size_offset_parity() {
        let mut types: IndexVec<TypId, Typ> = IndexVec::new();
        let magic_tid = types.push(Typ::dark("magic".into(), Align::BYTE, 0));
        let magic16_tid = types.push(Typ::dark("magic16".into(), Align::ALIGN16, 0));

        let mut fn_dark = make_fn("test", &Amd64Sysv);
        let b0 = fn_dark.blks.push(Blk::new("start"));
        fn_dark.start = b0;
        fn_dark.rpo = vec![b0];
        let p_id = fn_dark.new_tmp(Some("p"), Cls::Kl);
        let p1_id = fn_dark.new_tmp(Some("p1"), Cls::Kl);
        let c_m8 = Ref::Con(fn_dark.get_con(-8));
        fn_dark.blks[b0].ins = vec![
            Ins::new(
                Op::Parc,
                ValCls::Kl,
                Ref::Tmp(p_id),
                Ref::Type(magic_tid),
                Ref::None,
            ),
            Ins::new(Op::Add, ValCls::Kl, Ref::Tmp(p1_id), Ref::Tmp(p_id), c_m8),
        ];
        fn_dark.blks[b0].jmp = Jmp::new(JmpKind::Ret0, Ref::None);

        sysv::abi1(&mut fn_dark, &types, None, None).unwrap();
        assert_eq!(fn_dark.tmps[p_id].slot, Some(-4));
        assert_eq!(fn_dark.reg, 0);
        assert_eq!(
            fn_dark.blks[b0].ins,
            vec![Ins::new(
                Op::Add,
                ValCls::Kl,
                Ref::Tmp(p1_id),
                Ref::Tmp(p_id),
                c_m8
            )]
        );

        let mut fn_follow = make_fn("dark_then_scalar", &Amd64Sysv);
        let fb0 = fn_follow.blks.push(Blk::new("start"));
        fn_follow.start = fb0;
        fn_follow.rpo = vec![fb0];
        let regs: Vec<TmpId> = (0..6)
            .map(|_| fn_follow.new_tmp(Some("r"), Cls::Kl))
            .collect();
        let dark_id = fn_follow.new_tmp(Some("dark"), Cls::Kl);
        let s7_id = fn_follow.new_tmp(Some("s7"), Cls::Kl);
        let s8_id = fn_follow.new_tmp(Some("s8"), Cls::Kl);
        let mut ins: Vec<Ins> = regs
            .iter()
            .map(|&t| Ins::new(Op::Par, ValCls::Kl, Ref::Tmp(t), Ref::None, Ref::None))
            .collect();
        ins.push(Ins::new(
            Op::Parc,
            ValCls::Kl,
            Ref::Tmp(dark_id),
            Ref::Type(magic_tid),
            Ref::None,
        ));
        ins.push(Ins::new(
            Op::Par,
            ValCls::Kl,
            Ref::Tmp(s7_id),
            Ref::None,
            Ref::None,
        ));
        ins.push(Ins::new(
            Op::Par,
            ValCls::Kl,
            Ref::Tmp(s8_id),
            Ref::None,
            Ref::None,
        ));
        fn_follow.blks[fb0].ins = ins;
        fn_follow.blks[fb0].jmp = Jmp::new(JmpKind::Retl, Ref::Tmp(s7_id));

        sysv::abi1(&mut fn_follow, &types, None, None).unwrap();
        assert_eq!(fn_follow.tmps[dark_id].slot, Some(-4));
        assert_eq!(
            fn_follow.blks[fb0].ins,
            vec![
                Ins::new(
                    Op::Load,
                    ValCls::Kl,
                    Ref::Tmp(s8_id),
                    Ref::Slot(-6),
                    Ref::None,
                ),
                Ins::new(
                    Op::Load,
                    ValCls::Kl,
                    Ref::Tmp(s7_id),
                    Ref::Slot(-4),
                    Ref::None,
                ),
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    Ref::Tmp(regs[5]),
                    Ref::Tmp(TmpId(u32::from(R9))),
                    Ref::None,
                ),
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    Ref::Tmp(regs[4]),
                    Ref::Tmp(TmpId(u32::from(R8))),
                    Ref::None,
                ),
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    Ref::Tmp(regs[3]),
                    Ref::Tmp(TmpId(u32::from(RCX))),
                    Ref::None,
                ),
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    Ref::Tmp(regs[2]),
                    Ref::Tmp(TmpId(u32::from(RDX))),
                    Ref::None,
                ),
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    Ref::Tmp(regs[1]),
                    Ref::Tmp(TmpId(u32::from(RSI))),
                    Ref::None,
                ),
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    Ref::Tmp(regs[0]),
                    Ref::Tmp(TmpId(u32::from(RDI))),
                    Ref::None,
                ),
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    Ref::Tmp(TmpId(u32::from(RAX))),
                    Ref::Tmp(s7_id),
                    Ref::None,
                ),
            ]
        );
        assert_eq!(
            fn_follow.blks[fb0].jmp,
            Jmp::new(JmpKind::Ret0, Ref::Call(1))
        );

        let mut fn_al16 = make_fn("dark16_align", &Amd64Sysv);
        let ab0 = fn_al16.blks.push(Blk::new("start"));
        fn_al16.start = ab0;
        fn_al16.rpo = vec![ab0];
        let a_regs: Vec<TmpId> = (0..6)
            .map(|_| fn_al16.new_tmp(Some("r"), Cls::Kl))
            .collect();
        let a_s7 = fn_al16.new_tmp(Some("s7"), Cls::Kl);
        let a_d16 = fn_al16.new_tmp(Some("d16"), Cls::Kl);
        let a_s8 = fn_al16.new_tmp(Some("s8"), Cls::Kl);
        let mut a_ins: Vec<Ins> = a_regs
            .iter()
            .map(|&t| Ins::new(Op::Par, ValCls::Kl, Ref::Tmp(t), Ref::None, Ref::None))
            .collect();
        a_ins.push(Ins::new(
            Op::Par,
            ValCls::Kl,
            Ref::Tmp(a_s7),
            Ref::None,
            Ref::None,
        ));
        a_ins.push(Ins::new(
            Op::Parc,
            ValCls::Kl,
            Ref::Tmp(a_d16),
            Ref::Type(magic16_tid),
            Ref::None,
        ));
        a_ins.push(Ins::new(
            Op::Par,
            ValCls::Kl,
            Ref::Tmp(a_s8),
            Ref::None,
            Ref::None,
        ));
        fn_al16.blks[ab0].ins = a_ins;
        fn_al16.blks[ab0].jmp = Jmp::new(JmpKind::Ret0, Ref::None);

        sysv::abi1(&mut fn_al16, &types, None, None).unwrap();
        assert_eq!(fn_al16.tmps[a_d16].slot, Some(-8));
        assert_eq!(
            fn_al16.blks[ab0].ins[0],
            Ins::new(
                Op::Load,
                ValCls::Kl,
                Ref::Tmp(a_s8),
                Ref::Slot(-8),
                Ref::None
            )
        );
        assert_eq!(
            fn_al16.blks[ab0].ins[1],
            Ins::new(
                Op::Load,
                ValCls::Kl,
                Ref::Tmp(a_s7),
                Ref::Slot(-4),
                Ref::None
            )
        );
    }

    #[test]
    fn amd64_sysv_and_win64_reject_env_with_varargs() {
        let types: IndexVec<TypId, Typ> = IndexVec::new();

        let mut fn_sysv_def = make_fn("env_va_def", &Amd64Sysv);
        fn_sysv_def.vararg = true;
        let b0 = fn_sysv_def.blks.push(Blk::new("start"));
        fn_sysv_def.start = b0;
        fn_sysv_def.rpo = vec![b0];
        let e = Ref::Tmp(fn_sysv_def.new_tmp(Some("e"), Cls::Kl));
        fn_sysv_def.blks[b0].ins = vec![Ins::new(Op::Pare, ValCls::Kl, e, Ref::None, Ref::None)];
        fn_sysv_def.blks[b0].jmp = Jmp::new(JmpKind::Ret0, Ref::None);

        let err = sysv::abi1(&mut fn_sysv_def, &types, None, None).unwrap_err();
        match err {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "amd64_sysv");
                assert_eq!(message, "sysv abi does not support variadic env functions");
            }
            other => panic!("expected InvalidInput, got {other:?}"),
        }

        let mut fn_win_def = make_fn("env_va_def", &Amd64Win);
        fn_win_def.vararg = true;
        let wb0 = fn_win_def.blks.push(Blk::new("start"));
        fn_win_def.start = wb0;
        fn_win_def.rpo = vec![wb0];
        let we = Ref::Tmp(fn_win_def.new_tmp(Some("e"), Cls::Kl));
        fn_win_def.blks[wb0].ins = vec![Ins::new(Op::Pare, ValCls::Kl, we, Ref::None, Ref::None)];
        fn_win_def.blks[wb0].jmp = Jmp::new(JmpKind::Ret0, Ref::None);

        let werr = winabi::abi1(&mut fn_win_def, &types, None, None).unwrap_err();
        match werr {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "amd64_win");
                assert_eq!(message, "can't use env with varargs");
            }
            other => panic!("expected InvalidInput, got {other:?}"),
        }

        let mut interner = StringInterner::new();
        let sym = interner.intern("vcallee");
        let make_env_va_call = |target: &dyn TargetSpec| -> Fn {
            let mut fn_ = Fn::new("env_va_call", Lnk::default());
            fn_.bind_target_regs(target.reg_info());
            let bid = fn_.blks.push(Blk::new("start"));
            fn_.start = bid;
            fn_.rpo = vec![bid];
            let env_val = Ref::Tmp(fn_.new_tmp(Some("e"), Cls::Kl));
            let arg_val = Ref::Con(fn_.get_con(42));
            let callee = Ref::Con(fn_.new_con(Con::addr(
                Sym {
                    kind: SymKind::Glo,
                    id: sym,
                },
                0,
            )));
            fn_.blks[bid].ins = vec![
                Ins::new(Op::Arge, ValCls::Kl, Ref::None, env_val, Ref::None),
                Ins::new(Op::Argv, ValCls::Kw, Ref::None, Ref::None, Ref::None),
                Ins::new(Op::Arg, ValCls::Kw, Ref::None, arg_val, Ref::None),
                Ins::new(Op::Call, ValCls::Kw, Ref::None, callee, Ref::None),
            ];
            fn_.blks[bid].jmp = Jmp::new(JmpKind::Ret0, Ref::None);
            fn_
        };

        let mut fn_sysv_call = make_env_va_call(&Amd64Sysv);
        match sysv::abi1(&mut fn_sysv_call, &types, None, None).unwrap_err() {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "amd64_sysv");
                assert_eq!(message, "sysv abi does not support variadic env calls");
            }
            other => panic!("expected InvalidInput, got {other:?}"),
        }

        let mut fn_win_call = make_env_va_call(&Amd64Win);
        match winabi::abi1(&mut fn_win_call, &types, None, None).unwrap_err() {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "amd64_win");
                assert_eq!(message, "can't use env with varargs");
            }
            other => panic!("expected InvalidInput, got {other:?}"),
        }
    }

    #[test]
    fn amd64_reg_info_and_eightbyte_rle() {
        assert_eq!(
            Amd64Sysv.reg_info(),
            RegInfo {
                gpr0: RAX,
                ngpr: NGPR,
                fpr0: XMM0,
                nfpr: NFPR,
                rglob: RGLOB,
                nrglob: NRGLOB,
                rsave: &AMD64_SYSV_RSAVE,
                nrsave: [9, 15],
            }
        );
        assert_eq!(Amd64Apple.reg_info(), Amd64Sysv.reg_info());
        assert_eq!(
            Amd64Win.reg_info(),
            RegInfo {
                gpr0: RAX,
                ngpr: NGPR,
                fpr0: XMM0,
                nfpr: NFPR,
                rglob: RGLOB,
                nrglob: NRGLOB,
                rsave: &AMD64_WINABI_RSAVE,
                nrsave: [7, 15],
            }
        );

        assert_eq!(
            AMD64_SYSV_RSAVE,
            [
                RDI, RSI, RDX, RCX, R8, R9, R10, R11, RAX, XMM0, XMM1, XMM2, XMM3, XMM4, XMM5,
                XMM6, XMM7, XMM8, XMM9, XMM10, XMM11, XMM12, XMM13, XMM14,
            ]
        );
        assert_eq!(AMD64_SYSV_RCLOB, [RBX, R12, R13, R14, R15]);
        assert_eq!(
            AMD64_WINABI_RSAVE,
            [
                RCX, RDX, R8, R9, R10, R11, RAX, XMM0, XMM1, XMM2, XMM3, XMM4, XMM5, XMM6, XMM7,
                XMM8, XMM9, XMM10, XMM11, XMM12, XMM13, XMM14,
            ]
        );
        assert_eq!(AMD64_WINABI_RCLOB, [RBX, R12, R13, R14, R15, RSI, RDI]);
        assert_eq!(RGLOB, (1u64 << RBP) | (1u64 << RSP));

        assert_eq!(Amd64Sysv.kind(), TargetKind::Amd64Sysv);
        assert_eq!(Amd64Sysv.name(), "amd64_sysv");
        assert!(Amd64Sysv.can_sel());
        assert!(!Amd64Sysv.is_apple());
        assert!(!Amd64Sysv.is_windows());
        assert_eq!(Amd64Sysv.as_loc(), ".L");
        assert_eq!(Amd64Sysv.as_sym(), "");

        assert_eq!(Amd64Apple.kind(), TargetKind::Amd64Apple);
        assert_eq!(Amd64Apple.name(), "amd64_apple");
        assert!(Amd64Apple.can_sel());
        assert!(Amd64Apple.is_apple());
        assert!(!Amd64Apple.is_windows());
        assert_eq!(Amd64Apple.as_loc(), "L");
        assert_eq!(Amd64Apple.as_sym(), "_");

        assert_eq!(Amd64Win.kind(), TargetKind::Amd64Win);
        assert_eq!(Amd64Win.name(), "amd64_win");
        assert!(Amd64Win.can_sel());
        assert!(!Amd64Win.is_apple());
        assert!(Amd64Win.is_windows());
        assert_eq!(Amd64Win.as_loc(), "L");
        assert_eq!(Amd64Win.as_sym(), "");

        assert_eq!(AMD64_OP_TABLE.len(), 158);
        assert_eq!(
            AMD64_OP_TABLE[Op::Xxx as usize],
            Amd64OpInfo {
                nmem: 0,
                zflag: false,
                lflag: false,
            }
        );
        assert_eq!(
            AMD64_OP_TABLE[Op::Add as usize],
            Amd64OpInfo {
                nmem: 2,
                zflag: true,
                lflag: false,
            }
        );
        assert_eq!(
            AMD64_OP_TABLE[Op::Mul as usize],
            Amd64OpInfo {
                nmem: 2,
                zflag: false,
                lflag: false,
            }
        );
        assert_eq!(
            AMD64_OP_TABLE[Op::Sar as usize],
            Amd64OpInfo {
                nmem: 1,
                zflag: true,
                lflag: false,
            }
        );
        assert_eq!(
            AMD64_OP_TABLE[Op::Load as usize],
            Amd64OpInfo {
                nmem: 0,
                zflag: false,
                lflag: true,
            }
        );
        assert_eq!(
            AMD64_OP_TABLE[Op::Xcmp as usize],
            Amd64OpInfo {
                nmem: 1,
                zflag: true,
                lflag: false,
            }
        );
        assert_eq!(Amd64Sysv.mem_args(Op::Add), 2);
        assert_eq!(Amd64Win.mem_args(Op::Swap), 1);
        assert_eq!(Amd64Apple.mem_args(Op::Call), 0);

        let mut types: IndexVec<TypId, Typ> = IndexVec::new();
        let huge = Typ::compute_layout(
            "buf".into(),
            false,
            None,
            &[vec![(FieldKind::Byte, 1_073_741_824)]],
            &types,
            "test.ssa",
            1,
            0..1,
        )
        .unwrap();
        assert_eq!(
            typclass(&huge, &types).unwrap(),
            AClass {
                ty_size: 1_073_741_824,
                inmem: 1,
                align: Align::BYTE,
                size: 1_073_741_824,
                cls: [Cls::Kx, Cls::Kx],
                refs: [Ref::None, Ref::None],
            }
        );

        let ss = Typ::compute_layout(
            "ss".into(),
            false,
            None,
            &[vec![(FieldKind::Single, 2)]],
            &types,
            "test.ssa",
            2,
            0..1,
        )
        .unwrap();
        assert_eq!(
            typclass(&ss, &types).unwrap(),
            AClass {
                ty_size: 8,
                inmem: 0,
                align: Align::ALIGN4,
                size: 8,
                cls: [Cls::Kd, Cls::Kx],
                refs: [Ref::None, Ref::None],
            }
        );
        let ss_tid = types.push(ss);

        let ws = Typ::compute_layout(
            "ws".into(),
            false,
            None,
            &[vec![(FieldKind::Word, 1), (FieldKind::Single, 1)]],
            &types,
            "test.ssa",
            3,
            0..1,
        )
        .unwrap();
        assert_eq!(
            typclass(&ws, &types).unwrap(),
            AClass {
                ty_size: 8,
                inmem: 0,
                align: Align::ALIGN4,
                size: 8,
                cls: [Cls::Kl, Cls::Kx],
                refs: [Ref::None, Ref::None],
            }
        );

        let nested = Typ::compute_layout(
            "nested".into(),
            false,
            None,
            &[vec![(FieldKind::Typ(ss_tid), 1), (FieldKind::Word, 1)]],
            &types,
            "test.ssa",
            4,
            0..1,
        )
        .unwrap();
        assert_eq!(
            typclass(&nested, &types).unwrap(),
            AClass {
                ty_size: 12,
                inmem: 0,
                align: Align::ALIGN4,
                size: 16,
                cls: [Cls::Kd, Cls::Kl],
                refs: [Ref::None, Ref::None],
            }
        );

        let union_dl = Typ::compute_layout(
            "udl".into(),
            true,
            None,
            &[vec![(FieldKind::Double, 1)], vec![(FieldKind::Long, 1)]],
            &types,
            "test.ssa",
            5,
            0..1,
        )
        .unwrap();
        assert_eq!(
            typclass(&union_dl, &types).unwrap(),
            AClass {
                ty_size: 8,
                inmem: 0,
                align: Align::ALIGN8,
                size: 8,
                cls: [Cls::Kl, Cls::Kx],
                refs: [Ref::None, Ref::None],
            }
        );
    }

    #[test]
    fn amd64_sysv_vaarg_vastart_loop_weight_and_debug_dump() {
        let types: IndexVec<TypId, Typ> = IndexVec::new();
        let interner = StringInterner::new();
        let mut fn_ = make_fn("va_fn", &Amd64Sysv);
        fn_.vararg = true;
        let b0 = fn_.blks.push(Blk::new("start"));
        fn_.start = b0;
        fn_.rpo = vec![b0];
        let p0 = Ref::Tmp(fn_.new_tmp(Some("p0"), Cls::Kw));
        let ap = Ref::Tmp(fn_.new_tmp(Some("ap"), Cls::Kl));
        let out = Ref::Tmp(fn_.new_tmp(Some("v"), Cls::Kw));
        fn_.blks[b0].ins = vec![
            Ins::new(Op::Par, ValCls::Kw, p0, Ref::None, Ref::None),
            Ins::new(Op::Vastart, ValCls::Kw, Ref::None, ap, Ref::None),
            Ins::new(Op::Vaarg, ValCls::Kw, out, ap, Ref::None),
        ];
        fn_.blks[b0].jmp = Jmp::new(JmpKind::Retw, out);

        let mut loop_info = LoopInfo::default();
        loop_info.weight.set(b0, 10);

        let mut dbg_out = Vec::new();
        {
            let mut dbg = DebugCtx {
                flags: DebugFlags::A,
                interner: &interner,
                out: &mut dbg_out,
            };
            sysv::abi1(&mut fn_, &types, Some(&mut loop_info), Some(&mut dbg)).unwrap();
        }

        let c4 = Ref::Con(fn_.get_con(4));
        let c8 = Ref::Con(fn_.get_con(8));
        let c16 = Ref::Con(fn_.get_con(16));
        let c48 = Ref::Con(fn_.get_con(48));
        let c_m176 = Ref::Con(fn_.get_con(-176));
        let rbp = Ref::Tmp(TmpId(u32::from(RBP)));
        let rdi = Ref::Tmp(TmpId(u32::from(RDI)));
        let rax = Ref::Tmp(TmpId(u32::from(RAX)));

        let loc = Ref::Tmp(TmpId(67));
        let lreg = Ref::Tmp(TmpId(68));
        let nr = Ref::Tmp(TmpId(69));
        let breg_r0w = Ref::Tmp(TmpId(70));
        let breg_r1a = Ref::Tmp(TmpId(71));
        let breg_r0l = Ref::Tmp(TmpId(72));
        let breg_r1b = Ref::Tmp(TmpId(73));
        let lstk = Ref::Tmp(TmpId(74));
        let bstk_r0 = Ref::Tmp(TmpId(75));
        let bstk_r1 = Ref::Tmp(TmpId(76));
        let b_r0 = Ref::Tmp(TmpId(77));
        let b_r1 = Ref::Tmp(TmpId(78));
        let vs_r0a = Ref::Tmp(TmpId(79));
        let vs_r1a = Ref::Tmp(TmpId(80));
        let vs_r0b = Ref::Tmp(TmpId(81));
        let vs_r1b = Ref::Tmp(TmpId(82));
        let vs_r0c = Ref::Tmp(TmpId(83));

        assert_eq!(fn_.blks.len(), 4);
        let b_reg = fn_.blks[b0].s1.unwrap();
        let b_stk = fn_.blks[b0].s2.unwrap();
        let b_join = fn_.blks[b_reg].s1.unwrap();
        assert_eq!(fn_.blks[b_stk].s1, Some(b_join));
        assert_eq!(loop_info.weight[b0], 10);
        assert_eq!(loop_info.weight[b_join], 10);
        assert_eq!(loop_info.weight[b_reg], 10);
        assert_eq!(loop_info.weight[b_stk], 10);
        assert_eq!(fn_.blks[b0].jmp, Jmp::new(JmpKind::Jnz, b_r1));
        assert_eq!(
            fn_.blks[b0].ins,
            vec![
                Ins::new(Op::Copy, ValCls::Kw, p0, rdi, Ref::None),
                Ins::new(Op::Storew, ValCls::Kw, Ref::None, c8, ap),
                Ins::new(Op::Add, ValCls::Kl, vs_r0c, ap, c4),
                Ins::new(Op::Storew, ValCls::Kw, Ref::None, c48, vs_r0c),
                Ins::new(Op::Add, ValCls::Kl, vs_r0b, ap, c8),
                Ins::new(Op::Add, ValCls::Kl, vs_r1b, rbp, c16),
                Ins::new(Op::Storel, ValCls::Kw, Ref::None, vs_r1b, vs_r0b),
                Ins::new(Op::Add, ValCls::Kl, vs_r0a, ap, c16),
                Ins::new(Op::Add, ValCls::Kl, vs_r1a, rbp, c_m176),
                Ins::new(Op::Storel, ValCls::Kw, Ref::None, vs_r1a, vs_r0a),
                Ins::new(Op::Add, ValCls::Kl, b_r0, ap, Ref::CON_Z),
                Ins::new(Op::Loadsw, ValCls::Kl, nr, b_r0, Ref::None),
                Ins::new(Op::Cultw, ValCls::Kw, b_r1, nr, c48),
            ]
        );
        assert_eq!(
            fn_.blks[b_reg].ins,
            vec![
                Ins::new(Op::Add, ValCls::Kl, breg_r0l, ap, c16),
                Ins::new(Op::Load, ValCls::Kl, breg_r1b, breg_r0l, Ref::None),
                Ins::new(Op::Add, ValCls::Kl, lreg, breg_r1b, nr),
                Ins::new(Op::Add, ValCls::Kw, breg_r0w, nr, c8),
                Ins::new(Op::Add, ValCls::Kl, breg_r1a, ap, Ref::CON_Z),
                Ins::new(Op::Storew, ValCls::Kw, Ref::None, breg_r0w, breg_r1a),
            ]
        );
        assert_eq!(
            fn_.blks[b_stk].ins,
            vec![
                Ins::new(Op::Add, ValCls::Kl, bstk_r0, ap, c8),
                Ins::new(Op::Load, ValCls::Kl, lstk, bstk_r0, Ref::None),
                Ins::new(Op::Add, ValCls::Kl, bstk_r1, lstk, c8),
                Ins::new(Op::Storel, ValCls::Kw, Ref::None, bstk_r1, bstk_r0),
            ]
        );
        assert_eq!(
            fn_.blks[b_join].phis,
            vec![Phi {
                to: loc,
                cls: ValCls::Kl,
                args: vec![(b_stk, lstk), (b_reg, lreg)],
            }]
        );
        assert_eq!(
            fn_.blks[b_join].ins,
            vec![
                Ins::new(Op::Load, ValCls::Kw, out, loc, Ref::None),
                Ins::new(Op::Copy, ValCls::Kw, rax, out, Ref::None),
            ]
        );
        assert_eq!(fn_.blks[b_join].jmp, Jmp::new(JmpKind::Ret0, Ref::Call(1)));

        let mut expected_dbg = Vec::new();
        writeln!(&mut expected_dbg, "\n> After ABI lowering:").unwrap();
        print_fn(&fn_, &interner, &mut expected_dbg).unwrap();
        assert_eq!(
            String::from_utf8(dbg_out).unwrap(),
            String::from_utf8(expected_dbg).unwrap()
        );
    }

    #[test]
    fn amd64_win_shadow_space_struct_sizes_and_vararg_mirror() {
        let types: IndexVec<TypId, Typ> = IndexVec::new();
        let s4 = Typ::compute_layout(
            "s4".into(),
            false,
            None,
            &[vec![(FieldKind::Word, 1)]],
            &types,
            "test.ssa",
            1,
            0..1,
        )
        .unwrap();
        let s3 = Typ::compute_layout(
            "s3".into(),
            false,
            None,
            &[vec![(FieldKind::Byte, 3)]],
            &types,
            "test.ssa",
            2,
            0..1,
        )
        .unwrap();
        let s8 = Typ::compute_layout(
            "s8".into(),
            false,
            None,
            &[vec![(FieldKind::Long, 1)]],
            &types,
            "test.ssa",
            3,
            0..1,
        )
        .unwrap();
        let s16 = Typ::compute_layout(
            "s16".into(),
            false,
            None,
            &[vec![(FieldKind::Long, 2)]],
            &types,
            "test.ssa",
            4,
            0..1,
        )
        .unwrap();
        assert!(!winabi::type_is_by_copy(&s4));
        assert!(winabi::type_is_by_copy(&s3));
        assert!(!winabi::type_is_by_copy(&s8));
        assert!(winabi::type_is_by_copy(&s16));

        let mut interner = StringInterner::new();
        let sym = interner.intern("vfn");
        let mut fn_ = make_fn("win_va_caller", &Amd64Win);
        let b0 = fn_.blks.push(Blk::new("start"));
        fn_.start = b0;
        fn_.rpo = vec![b0];
        let a0 = Ref::Tmp(fn_.new_tmp(Some("a0"), Cls::Kl));
        let f1 = Ref::Tmp(fn_.new_tmp(Some("f1"), Cls::Kd));
        let res = Ref::Tmp(fn_.new_tmp(Some("res"), Cls::Kw));
        let callee = Ref::Con(fn_.new_con(Con::addr(
            Sym {
                kind: SymKind::Glo,
                id: sym,
            },
            0,
        )));
        fn_.blks[b0].ins = vec![
            Ins::new(Op::Par, ValCls::Kl, a0, Ref::None, Ref::None),
            Ins::new(Op::Par, ValCls::Kd, f1, Ref::None, Ref::None),
            Ins::new(Op::Arg, ValCls::Kl, Ref::None, a0, Ref::None),
            Ins::new(Op::Argv, ValCls::Kw, Ref::None, Ref::None, Ref::None),
            Ins::new(Op::Arg, ValCls::Kd, Ref::None, f1, Ref::None),
            Ins::new(Op::Call, ValCls::Kw, res, callee, Ref::None),
        ];
        fn_.blks[b0].jmp = Jmp::new(JmpKind::Retw, res);

        let mut dbg_out = Vec::new();
        {
            let mut dbg = DebugCtx {
                flags: DebugFlags::A,
                interner: &interner,
                out: &mut dbg_out,
            };
            winabi::abi1(&mut fn_, &types, None, Some(&mut dbg)).unwrap();
        }

        let c32 = Ref::Con(fn_.get_con(32));
        let c_m32 = Ref::Con(fn_.get_con(-32));
        let expected_call_arg = Ref::Call(1 | (0b0011 << 4) | (0b0010 << 8));
        assert_eq!(fn_.reg, (1u64 << RCX) | (1u64 << XMM1));
        assert_eq!(
            fn_.blks[b0].ins,
            vec![
                Ins::new(
                    Op::Copy,
                    ValCls::Kd,
                    f1,
                    Ref::Tmp(TmpId(u32::from(XMM1))),
                    Ref::None,
                ),
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    a0,
                    Ref::Tmp(TmpId(u32::from(RCX))),
                    Ref::None,
                ),
                Ins::new(Op::Salloc, ValCls::Kl, Ref::None, c32, Ref::None),
                Ins::new(
                    Op::Copy,
                    ValCls::Kd,
                    Ref::Tmp(TmpId(u32::from(XMM1))),
                    f1,
                    Ref::None,
                ),
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    Ref::Tmp(TmpId(u32::from(RCX))),
                    a0,
                    Ref::None,
                ),
                Ins::new(
                    Op::Cast,
                    ValCls::Kl,
                    Ref::Tmp(TmpId(u32::from(RDX))),
                    Ref::Tmp(TmpId(u32::from(XMM1))),
                    Ref::None,
                ),
                Ins::new(Op::Call, ValCls::Kw, Ref::None, callee, expected_call_arg),
                Ins::new(
                    Op::Copy,
                    ValCls::Kw,
                    res,
                    Ref::Tmp(TmpId(u32::from(RAX))),
                    Ref::None,
                ),
                Ins::new(Op::Salloc, ValCls::Kl, Ref::None, c_m32, Ref::None),
                Ins::new(
                    Op::Copy,
                    ValCls::Kw,
                    Ref::Tmp(TmpId(u32::from(RAX))),
                    res,
                    Ref::None,
                ),
            ]
        );
        assert_eq!(fn_.blks[b0].jmp, Jmp::new(JmpKind::Ret0, Ref::Call(1)));

        let mut expected_dbg = Vec::new();
        writeln!(&mut expected_dbg, "\n> After ABI lowering:").unwrap();
        print_fn(&fn_, &interner, &mut expected_dbg).unwrap();
        assert_eq!(
            String::from_utf8(dbg_out).unwrap(),
            String::from_utf8(expected_dbg).unwrap()
        );
    }

    #[test]
    fn amd64_hidden_return_pointers_and_win64_valist() {
        let mut types: IndexVec<TypId, Typ> = IndexVec::new();
        let big24 = Typ::compute_layout(
            "big24".into(),
            false,
            None,
            &[vec![(FieldKind::Long, 3)]],
            &types,
            "test.ssa",
            1,
            0..1,
        )
        .unwrap();
        let big24_tid = types.push(big24);

        let mut fn_sysv = make_fn("sysv_bigret", &Amd64Sysv);
        fn_sysv.retty = Some(big24_tid);
        let sb0 = fn_sysv.blks.push(Blk::new("start"));
        fn_sysv.start = sb0;
        fn_sysv.rpo = vec![sb0];
        let src = Ref::Tmp(fn_sysv.new_tmp(Some("src"), Cls::Kl));
        fn_sysv.blks[sb0].ins = vec![Ins::new(Op::Par, ValCls::Kl, src, Ref::None, Ref::None)];
        fn_sysv.blks[sb0].jmp = Jmp::new(JmpKind::Retc, src);

        sysv::abi1(&mut fn_sysv, &types, None, None).unwrap();
        let sysv_retr = fn_sysv.retr;
        assert_eq!(sysv_retr, Ref::Tmp(TmpId(65)));
        assert_eq!(fn_sysv.reg, (1u64 << RDI) | (1u64 << RSI));
        assert_eq!(
            fn_sysv.blks[sb0].ins,
            vec![
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    src,
                    Ref::Tmp(TmpId(u32::from(RSI))),
                    Ref::None,
                ),
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    sysv_retr,
                    Ref::Tmp(TmpId(u32::from(RDI))),
                    Ref::None,
                ),
                Ins::new(Op::Blit0, ValCls::Kw, Ref::None, src, sysv_retr),
                Ins::new(Op::Blit1, ValCls::Kw, Ref::None, Ref::Int(24), Ref::None),
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    Ref::Tmp(TmpId(u32::from(RAX))),
                    sysv_retr,
                    Ref::None,
                ),
            ]
        );
        assert_eq!(fn_sysv.blks[sb0].jmp, Jmp::new(JmpKind::Ret0, Ref::Call(1)));

        let mut fn_win = make_fn("win_bigret", &Amd64Win);
        fn_win.retty = Some(big24_tid);
        let wb0 = fn_win.blks.push(Blk::new("start"));
        fn_win.start = wb0;
        fn_win.rpo = vec![wb0];
        let wsrc = Ref::Tmp(fn_win.new_tmp(Some("src"), Cls::Kl));
        fn_win.blks[wb0].ins = vec![Ins::new(Op::Par, ValCls::Kl, wsrc, Ref::None, Ref::None)];
        fn_win.blks[wb0].jmp = Jmp::new(JmpKind::Retc, wsrc);

        winabi::abi1(&mut fn_win, &types, None, None).unwrap();
        let win_retr = fn_win.retr;
        assert_eq!(win_retr, Ref::Tmp(TmpId(65)));
        assert_eq!(fn_win.reg, (1u64 << RCX) | (1u64 << RDX));
        assert_eq!(
            fn_win.blks[wb0].ins,
            vec![
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    wsrc,
                    Ref::Tmp(TmpId(u32::from(RDX))),
                    Ref::None,
                ),
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    win_retr,
                    Ref::Tmp(TmpId(u32::from(RCX))),
                    Ref::None,
                ),
                Ins::new(Op::Blit0, ValCls::Kw, Ref::None, wsrc, win_retr),
                Ins::new(Op::Blit1, ValCls::Kw, Ref::None, Ref::Int(24), Ref::None),
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    Ref::Tmp(TmpId(u32::from(RAX))),
                    win_retr,
                    Ref::None,
                ),
            ]
        );
        assert_eq!(fn_win.blks[wb0].jmp, Jmp::new(JmpKind::Ret0, Ref::Call(1)));

        let mut fn_win_va = make_fn("win_va", &Amd64Win);
        fn_win_va.vararg = true;
        let vb0 = fn_win_va.blks.push(Blk::new("start"));
        fn_win_va.start = vb0;
        fn_win_va.rpo = vec![vb0];
        let p0 = Ref::Tmp(fn_win_va.new_tmp(Some("p0"), Cls::Kw));
        let ap = Ref::Tmp(fn_win_va.new_tmp(Some("ap"), Cls::Kl));
        let out = Ref::Tmp(fn_win_va.new_tmp(Some("v"), Cls::Kl));
        fn_win_va.blks[vb0].ins = vec![
            Ins::new(Op::Par, ValCls::Kw, p0, Ref::None, Ref::None),
            Ins::new(Op::Vastart, ValCls::Kw, Ref::None, ap, Ref::None),
            Ins::new(Op::Vaarg, ValCls::Kl, out, ap, Ref::None),
        ];
        fn_win_va.blks[vb0].jmp = Jmp::new(JmpKind::Retl, out);

        winabi::abi1(&mut fn_win_va, &types, None, None).unwrap();
        let c8 = Ref::Con(fn_win_va.get_con(8));
        let c24 = Ref::Con(fn_win_va.get_con(24));
        let va_inc = Ref::Tmp(TmpId(67));
        let va_ptr = Ref::Tmp(TmpId(68));
        let vs_off = Ref::Tmp(TmpId(69));
        assert_eq!(
            fn_win_va.blks[vb0].ins,
            vec![
                Ins::new(
                    Op::Copy,
                    ValCls::Kw,
                    p0,
                    Ref::Tmp(TmpId(u32::from(RCX))),
                    Ref::None,
                ),
                Ins::new(
                    Op::Add,
                    ValCls::Kl,
                    vs_off,
                    Ref::Tmp(TmpId(u32::from(RBP))),
                    c24,
                ),
                Ins::new(Op::Storel, ValCls::Kw, Ref::None, vs_off, ap),
                Ins::new(Op::Load, ValCls::Kl, va_ptr, ap, Ref::None),
                Ins::new(Op::Load, ValCls::Kl, out, va_ptr, Ref::None),
                Ins::new(Op::Add, ValCls::Kl, va_inc, va_ptr, c8),
                Ins::new(Op::Storel, ValCls::Kw, Ref::None, va_inc, ap),
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    Ref::Tmp(TmpId(u32::from(RAX))),
                    out,
                    Ref::None,
                ),
            ]
        );
        assert_eq!(
            fn_win_va.blks[vb0].jmp,
            Jmp::new(JmpKind::Ret0, Ref::Call(1))
        );
    }

    fn assert_invalid_input(err: CompileError, expected_ctx: &str, expected_msg: &str) {
        match err {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, expected_ctx);
                assert_eq!(message, expected_msg);
            }
            other => panic!("expected InvalidInput, got {other:?}"),
        }
    }

    fn assert_internal_err(err: CompileError, expected_pass: &str, expected_msg: &str) {
        match err {
            CompileError::Internal { pass, message } => {
                assert_eq!(pass, expected_pass);
                assert_eq!(message, expected_msg);
            }
            other => panic!("expected Internal, got {other:?}"),
        }
    }

    #[test]
    fn amd64_huge_dark_type_overflow_rejected() {
        let mut types: IndexVec<TypId, Typ> = IndexVec::new();
        let big_tid = types.push(Typ::dark(
            "big".into(),
            Align::ALIGN8,
            9_223_372_036_854_775_801,
        ));
        let big_hi_tid = types.push(Typ::dark("big_hi".into(), Align::ALIGN8, 1u64 << 63));
        let stk_align_t1_tid =
            types.push(Typ::dark("t1".into(), Align::ALIGN8, 0x8000_0000_0000_0000));
        let stk_align_t2_tid =
            types.push(Typ::dark("t2".into(), Align::ALIGN8, 0x7FFF_FFFF_FFFF_FFF8));
        let mut interner = StringInterner::new();
        let callee_sym = interner.intern("sink");

        let make_call_fn = |name: &str,
                            target: &dyn TargetSpec,
                            arg_tids: &[TypId],
                            ret_tid: Option<TypId>|
         -> Fn {
            let mut fn_ = Fn::new(name, Lnk::default());
            fn_.bind_target_regs(target.reg_info());
            let b0 = fn_.blks.push(Blk::new("start"));
            fn_.start = b0;
            fn_.rpo = vec![b0];
            let ptr = Ref::Tmp(fn_.new_tmp(Some("ptr"), Cls::Kl));
            let res = Ref::Tmp(fn_.new_tmp(Some("res"), Cls::Kl));
            let callee = Ref::Con(fn_.new_con(Con::addr(
                Sym {
                    kind: SymKind::Glo,
                    id: callee_sym,
                },
                0,
            )));
            let mut ins: Vec<Ins> = arg_tids
                .iter()
                .map(|&tid| Ins::new(Op::Argc, ValCls::Kl, Ref::None, Ref::Type(tid), ptr))
                .collect();
            ins.push(Ins::new(
                Op::Call,
                ValCls::Kl,
                res,
                callee,
                ret_tid.map_or(Ref::None, Ref::Type),
            ));
            fn_.blks[b0].ins = ins;
            fn_.blks[b0].jmp = Jmp::new(JmpKind::Ret0, Ref::None);
            fn_
        };

        let make_retty_fn = |name: &str, target: &dyn TargetSpec, tid: TypId| -> Fn {
            let mut fn_ = Fn::new(name, Lnk::default());
            fn_.bind_target_regs(target.reg_info());
            fn_.retty = Some(tid);
            let b0 = fn_.blks.push(Blk::new("start"));
            fn_.start = b0;
            fn_.rpo = vec![b0];
            let src = Ref::Tmp(fn_.new_tmp(Some("src"), Cls::Kl));
            fn_.blks[b0].ins = vec![Ins::new(Op::Par, ValCls::Kl, src, Ref::None, Ref::None)];
            fn_.blks[b0].jmp = Jmp::new(JmpKind::Retc, src);
            fn_
        };

        let mut fn_sysv_one = make_call_fn("sysv_one_big", &Amd64Sysv, &[big_tid], None);
        assert_invalid_input(
            sysv::abi1(&mut fn_sysv_one, &types, None, None).unwrap_err(),
            "amd64_sysv",
            "stack size 9223372036854775808 overflows signed 64-bit integer",
        );

        let mut fn_sysv_two = make_call_fn("sysv_two_big", &Amd64Sysv, &[big_tid, big_tid], None);
        assert_invalid_input(
            sysv::abi1(&mut fn_sysv_two, &types, None, None).unwrap_err(),
            "amd64_sysv",
            "call stack argument size overflow",
        );

        let mut fn_sysv_stk_align = make_call_fn(
            "sysv_stk_align_overflow",
            &Amd64Sysv,
            &[stk_align_t1_tid, stk_align_t2_tid],
            None,
        );
        assert_invalid_input(
            sysv::abi1(&mut fn_sysv_stk_align, &types, None, None).unwrap_err(),
            "amd64_sysv",
            "stack size 18446744073709551608 overflows alignment 16",
        );

        let mut fn_sysv_retpad = make_call_fn("sysv_retpad_big", &Amd64Sysv, &[], Some(big_tid));
        assert_invalid_input(
            sysv::abi1(&mut fn_sysv_retpad, &types, None, None).unwrap_err(),
            "amd64_sysv",
            "allocation size 9223372036854775808 overflows maximum stack allocation",
        );

        let mut fn_sysv_retty = make_retty_fn("sysv_big_retty", &Amd64Sysv, big_tid);
        assert_invalid_input(
            sysv::abi1(&mut fn_sysv_retty, &types, None, None).unwrap_err(),
            "sysv_big_retty",
            "aggregate blit size 9223372036854775801 overflows 32-bit signed integer",
        );

        let mut fn_win_one = make_call_fn("win_one_big", &Amd64Win, &[big_tid], None);
        assert_invalid_input(
            winabi::abi1(&mut fn_win_one, &types, None, None).unwrap_err(),
            "amd64_win",
            "allocation size 9223372036854775801 overflows maximum stack allocation",
        );

        let mut fn_win_two = make_call_fn("win_two_big", &Amd64Win, &[big_tid, big_tid], None);
        assert_invalid_input(
            winabi::abi1(&mut fn_win_two, &types, None, None).unwrap_err(),
            "amd64_win",
            "allocation size 9223372036854775801 overflows maximum stack allocation",
        );

        let mut fn_win_retpad = make_call_fn("win_retpad_big", &Amd64Win, &[], Some(big_tid));
        assert_invalid_input(
            winabi::abi1(&mut fn_win_retpad, &types, None, None).unwrap_err(),
            "amd64_win",
            "allocation size 9223372036854775801 overflows maximum stack allocation",
        );

        let mut fn_win_retpad_hi =
            make_call_fn("win_retpad_big_hi", &Amd64Win, &[], Some(big_hi_tid));
        assert_invalid_input(
            winabi::abi1(&mut fn_win_retpad_hi, &types, None, None).unwrap_err(),
            "amd64_win",
            "allocation size 9223372036854775808 overflows maximum stack allocation",
        );

        let mut fn_win_retty = make_retty_fn("win_big_retty", &Amd64Win, big_tid);
        assert_invalid_input(
            winabi::abi1(&mut fn_win_retty, &types, None, None).unwrap_err(),
            "win_big_retty",
            "aggregate blit size 9223372036854775801 overflows 32-bit signed integer",
        );
    }

    #[test]
    fn amd64_call_aggregate_passing_and_returns() {
        let mut types: IndexVec<TypId, Typ> = IndexVec::new();
        let pair_tid = types.push(
            Typ::compute_layout(
                "pair".into(),
                false,
                None,
                &[vec![(FieldKind::Long, 1), (FieldKind::Double, 1)]],
                &types,
                "test.ssa",
                1,
                0..1,
            )
            .unwrap(),
        );
        let mem16_tid = types.push(
            Typ::compute_layout(
                "mem16".into(),
                false,
                Some(Align::ALIGN16),
                &[vec![(FieldKind::Long, 3)]],
                &types,
                "test.ssa",
                2,
                0..1,
            )
            .unwrap(),
        );
        let s4_tid = types.push(
            Typ::compute_layout(
                "s4".into(),
                false,
                None,
                &[vec![(FieldKind::Word, 1)]],
                &types,
                "test.ssa",
                3,
                0..1,
            )
            .unwrap(),
        );
        let big24_tid = types.push(
            Typ::compute_layout(
                "big24".into(),
                false,
                None,
                &[vec![(FieldKind::Long, 3)]],
                &types,
                "test.ssa",
                4,
                0..1,
            )
            .unwrap(),
        );

        let mut interner = StringInterner::new();
        let callee_sym = interner.intern("agg_callee");

        let mut fn_sysv = make_fn("sysv_agg_call", &Amd64Sysv);
        let sb0 = fn_sysv.blks.push(Blk::new("start"));
        fn_sysv.start = sb0;
        fn_sysv.rpo = vec![sb0];
        let pair_ptr = Ref::Tmp(fn_sysv.new_tmp(Some("pair_ptr"), Cls::Kl));
        let mem16_ptr = Ref::Tmp(fn_sysv.new_tmp(Some("mem16_ptr"), Cls::Kl));
        let scalars: Vec<Ref> = (0..6)
            .map(|_| Ref::Tmp(fn_sysv.new_tmp(Some("s"), Cls::Kl)))
            .collect();
        let sysv_res = Ref::Tmp(fn_sysv.new_tmp(Some("res"), Cls::Kl));
        let sysv_callee = Ref::Con(fn_sysv.new_con(Con::addr(
            Sym {
                kind: SymKind::Glo,
                id: callee_sym,
            },
            0,
        )));
        fn_sysv.blks[sb0].ins = vec![
            Ins::new(
                Op::Argc,
                ValCls::Kl,
                Ref::None,
                Ref::Type(pair_tid),
                pair_ptr,
            ),
            Ins::new(Op::Arg, ValCls::Kl, Ref::None, scalars[0], Ref::None),
            Ins::new(Op::Arg, ValCls::Kl, Ref::None, scalars[1], Ref::None),
            Ins::new(Op::Arg, ValCls::Kl, Ref::None, scalars[2], Ref::None),
            Ins::new(Op::Arg, ValCls::Kl, Ref::None, scalars[3], Ref::None),
            Ins::new(Op::Arg, ValCls::Kl, Ref::None, scalars[4], Ref::None),
            Ins::new(Op::Arg, ValCls::Kl, Ref::None, scalars[5], Ref::None),
            Ins::new(
                Op::Argc,
                ValCls::Kl,
                Ref::None,
                Ref::Type(mem16_tid),
                mem16_ptr,
            ),
            Ins::new(
                Op::Call,
                ValCls::Kl,
                sysv_res,
                sysv_callee,
                Ref::Type(pair_tid),
            ),
        ];
        fn_sysv.blks[sb0].jmp = Jmp::new(JmpKind::Ret0, Ref::None);

        sysv::abi1(&mut fn_sysv, &types, None, None).unwrap();

        let c0 = Ref::Con(fn_sysv.get_con(0));
        let c8 = Ref::Con(fn_sysv.get_con(8));
        let c16 = Ref::Con(fn_sysv.get_con(16));
        let c48 = Ref::Con(fn_sysv.get_con(48));
        let c_m48 = Ref::Con(fn_sysv.get_con(-48));
        let r_ret_off = Ref::Tmp(TmpId(73));
        let ret_ref1 = Ref::Tmp(TmpId(74));
        let ret_ref0 = Ref::Tmp(TmpId(75));
        let r_pair_off = Ref::Tmp(TmpId(76));
        let r_stk = Ref::Tmp(TmpId(77));
        let r_s5 = Ref::Tmp(TmpId(78));
        let r_mem16 = Ref::Tmp(TmpId(79));
        let expected_sysv_ca = Ref::Call(1 | (1 << 2) | (6 << 4) | (1 << 8));

        assert_eq!(
            fn_sysv.blks[sb0].ins,
            vec![
                Ins::new(Op::Alloc8, ValCls::Kl, sysv_res, c16, Ref::None),
                Ins::new(Op::Salloc, ValCls::Kl, r_stk, c48, Ref::None),
                Ins::new(Op::Add, ValCls::Kl, r_mem16, r_stk, c16),
                Ins::new(Op::Blit0, ValCls::Kw, Ref::None, mem16_ptr, r_mem16),
                Ins::new(Op::Blit1, ValCls::Kw, Ref::None, Ref::Int(32), Ref::None),
                Ins::new(Op::Add, ValCls::Kl, r_s5, r_stk, c0),
                Ins::new(Op::Storel, ValCls::Kw, Ref::None, scalars[5], r_s5),
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    Ref::Tmp(TmpId(u32::from(R9))),
                    scalars[4],
                    Ref::None,
                ),
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    Ref::Tmp(TmpId(u32::from(R8))),
                    scalars[3],
                    Ref::None,
                ),
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    Ref::Tmp(TmpId(u32::from(RCX))),
                    scalars[2],
                    Ref::None,
                ),
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    Ref::Tmp(TmpId(u32::from(RDX))),
                    scalars[1],
                    Ref::None,
                ),
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    Ref::Tmp(TmpId(u32::from(RSI))),
                    scalars[0],
                    Ref::None,
                ),
                Ins::new(
                    Op::Load,
                    ValCls::Kl,
                    Ref::Tmp(TmpId(u32::from(RDI))),
                    pair_ptr,
                    Ref::None,
                ),
                Ins::new(Op::Add, ValCls::Kl, r_pair_off, pair_ptr, c8),
                Ins::new(
                    Op::Load,
                    ValCls::Kd,
                    Ref::Tmp(TmpId(u32::from(XMM0))),
                    r_pair_off,
                    Ref::None,
                ),
                Ins::new(
                    Op::Call,
                    ValCls::Kl,
                    Ref::None,
                    sysv_callee,
                    expected_sysv_ca,
                ),
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    ret_ref0,
                    Ref::Tmp(TmpId(u32::from(RAX))),
                    Ref::None,
                ),
                Ins::new(
                    Op::Copy,
                    ValCls::Kd,
                    ret_ref1,
                    Ref::Tmp(TmpId(u32::from(XMM0))),
                    Ref::None,
                ),
                Ins::new(Op::Storel, ValCls::Kw, Ref::None, ret_ref0, sysv_res),
                Ins::new(Op::Add, ValCls::Kl, r_ret_off, sysv_res, c8),
                Ins::new(Op::Storel, ValCls::Kw, Ref::None, ret_ref1, r_ret_off),
                Ins::new(Op::Salloc, ValCls::Kl, Ref::None, c_m48, Ref::None),
            ]
        );
        assert_eq!(fn_sysv.blks[sb0].jmp, Jmp::new(JmpKind::Ret0, Ref::None));

        let mut fn_win_small = make_fn("win_small_agg_call", &Amd64Win);
        let ws_b0 = fn_win_small.blks.push(Blk::new("start"));
        fn_win_small.start = ws_b0;
        fn_win_small.rpo = vec![ws_b0];
        let s4_ptr = Ref::Tmp(fn_win_small.new_tmp(Some("s4_ptr"), Cls::Kl));
        let ws_res = Ref::Tmp(fn_win_small.new_tmp(Some("res"), Cls::Kl));
        let ws_callee = Ref::Con(fn_win_small.new_con(Con::addr(
            Sym {
                kind: SymKind::Glo,
                id: callee_sym,
            },
            0,
        )));
        fn_win_small.blks[ws_b0].ins = vec![
            Ins::new(Op::Argc, ValCls::Kl, Ref::None, Ref::Type(s4_tid), s4_ptr),
            Ins::new(Op::Call, ValCls::Kl, ws_res, ws_callee, Ref::Type(s4_tid)),
        ];
        fn_win_small.blks[ws_b0].jmp = Jmp::new(JmpKind::Ret0, Ref::None);

        winabi::abi1(&mut fn_win_small, &types, None, None).unwrap();

        let ws_c8 = Ref::Con(fn_win_small.get_con(8));
        let ws_c32 = Ref::Con(fn_win_small.get_con(32));
        let ws_cm32 = Ref::Con(fn_win_small.get_con(-32));
        let ws_copy = Ref::Tmp(TmpId(66));
        assert_eq!(
            fn_win_small.blks[ws_b0].ins,
            vec![
                Ins::new(Op::Alloc8, ValCls::Kl, ws_res, ws_c8, Ref::None),
                Ins::new(Op::Salloc, ValCls::Kl, Ref::None, ws_c32, Ref::None),
                Ins::new(
                    Op::Load,
                    ValCls::Kw,
                    Ref::Tmp(TmpId(u32::from(RCX))),
                    s4_ptr,
                    Ref::None,
                ),
                Ins::new(
                    Op::Call,
                    ValCls::Kl,
                    Ref::None,
                    ws_callee,
                    Ref::Call(1 | (0b0001 << 4)),
                ),
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    ws_copy,
                    Ref::Tmp(TmpId(u32::from(RAX))),
                    Ref::None,
                ),
                Ins::new(Op::Storel, ValCls::Kw, Ref::None, ws_copy, ws_res),
                Ins::new(Op::Salloc, ValCls::Kl, Ref::None, ws_cm32, Ref::None),
            ]
        );

        let mut fn_win_big = make_fn("win_big_agg_call", &Amd64Win);
        let wb_b0 = fn_win_big.blks.push(Blk::new("start"));
        fn_win_big.start = wb_b0;
        fn_win_big.rpo = vec![wb_b0];
        let big_ptr = Ref::Tmp(fn_win_big.new_tmp(Some("big_ptr"), Cls::Kl));
        let wb_res = Ref::Tmp(fn_win_big.new_tmp(Some("res"), Cls::Kl));
        let wb_callee = Ref::Con(fn_win_big.new_con(Con::addr(
            Sym {
                kind: SymKind::Glo,
                id: callee_sym,
            },
            0,
        )));
        fn_win_big.blks[wb_b0].ins = vec![
            Ins::new(
                Op::Argc,
                ValCls::Kl,
                Ref::None,
                Ref::Type(big24_tid),
                big_ptr,
            ),
            Ins::new(
                Op::Call,
                ValCls::Kl,
                wb_res,
                wb_callee,
                Ref::Type(big24_tid),
            ),
        ];
        fn_win_big.blks[wb_b0].jmp = Jmp::new(JmpKind::Ret0, Ref::None);

        winabi::abi1(&mut fn_win_big, &types, None, None).unwrap();

        let wb_c24 = Ref::Con(fn_win_big.get_con(24));
        let wb_c32 = Ref::Con(fn_win_big.get_con(32));
        let wb_cm32 = Ref::Con(fn_win_big.get_con(-32));
        let wb_ret_pad = Ref::Tmp(TmpId(66));
        let wb_arg_copy = Ref::Tmp(TmpId(68));
        assert_eq!(
            fn_win_big.blks[wb_b0].ins,
            vec![
                Ins::new(Op::Alloc8, ValCls::Kl, wb_ret_pad, wb_c24, Ref::None),
                Ins::new(Op::Alloc8, ValCls::Kl, wb_arg_copy, wb_c24, Ref::None),
                Ins::new(Op::Salloc, ValCls::Kl, Ref::None, wb_c32, Ref::None),
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    Ref::Tmp(TmpId(u32::from(RDX))),
                    wb_arg_copy,
                    Ref::None,
                ),
                Ins::new(Op::Blit0, ValCls::Kw, Ref::None, big_ptr, wb_arg_copy),
                Ins::new(Op::Blit1, ValCls::Kw, Ref::None, Ref::Int(24), Ref::None),
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    Ref::Tmp(TmpId(u32::from(RCX))),
                    wb_ret_pad,
                    Ref::None,
                ),
                Ins::new(
                    Op::Call,
                    ValCls::Kl,
                    Ref::None,
                    wb_callee,
                    Ref::Call(1 | (0b0011 << 4)),
                ),
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    wb_res,
                    Ref::Tmp(TmpId(u32::from(RAX))),
                    Ref::None,
                ),
                Ins::new(Op::Salloc, ValCls::Kl, Ref::None, wb_cm32, Ref::None),
            ]
        );
    }

    #[test]
    fn amd64_sysv_fp_vaarg_and_chpred_phi_rewrite() {
        let types: IndexVec<TypId, Typ> = IndexVec::new();
        let mut fn_ = make_fn("fp_va_fn", &Amd64Sysv);
        fn_.vararg = true;
        let b0 = fn_.blks.push(Blk::new("start"));
        let b1 = fn_.blks.push(Blk::new("join"));
        fn_.start = b0;
        fn_.rpo = vec![b0, b1];

        let f0 = Ref::Tmp(fn_.new_tmp(Some("f0"), Cls::Kd));
        let ap = Ref::Tmp(fn_.new_tmp(Some("ap"), Cls::Kl));
        let out = Ref::Tmp(fn_.new_tmp(Some("v"), Cls::Kd));
        let merged = Ref::Tmp(fn_.new_tmp(Some("merged"), Cls::Kd));
        fn_.blks[b0].ins = vec![
            Ins::new(Op::Par, ValCls::Kd, f0, Ref::None, Ref::None),
            Ins::new(Op::Vastart, ValCls::Kw, Ref::None, ap, Ref::None),
            Ins::new(Op::Vaarg, ValCls::Kd, out, ap, Ref::None),
        ];
        fn_.blks[b0].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        fn_.blks[b0].s1 = Some(b1);

        fn_.blks[b1].phis = vec![Phi {
            to: merged,
            cls: ValCls::Kd,
            args: vec![(b0, out)],
        }];
        fn_.blks[b1].jmp = Jmp::new(JmpKind::Retd, merged);

        sysv::abi1(&mut fn_, &types, None, None).unwrap();

        let c0 = Ref::Con(fn_.get_con(0));
        let c4 = Ref::Con(fn_.get_con(4));
        let c8 = Ref::Con(fn_.get_con(8));
        let c16 = Ref::Con(fn_.get_con(16));
        let c64 = Ref::Con(fn_.get_con(64));
        let c176 = Ref::Con(fn_.get_con(176));
        let c_m176 = Ref::Con(fn_.get_con(-176));
        let rbp = Ref::Tmp(TmpId(u32::from(RBP)));
        let xmm0 = Ref::Tmp(TmpId(u32::from(XMM0)));

        let loc = Ref::Tmp(TmpId(68));
        let lreg = Ref::Tmp(TmpId(69));
        let nr = Ref::Tmp(TmpId(70));
        let breg_r0w = Ref::Tmp(TmpId(71));
        let breg_r1a = Ref::Tmp(TmpId(72));
        let breg_r0l = Ref::Tmp(TmpId(73));
        let breg_r1b = Ref::Tmp(TmpId(74));
        let lstk = Ref::Tmp(TmpId(75));
        let bstk_r0 = Ref::Tmp(TmpId(76));
        let bstk_r1 = Ref::Tmp(TmpId(77));
        let b_r0 = Ref::Tmp(TmpId(78));
        let b_r1 = Ref::Tmp(TmpId(79));
        let vs_r0a = Ref::Tmp(TmpId(80));
        let vs_r1a = Ref::Tmp(TmpId(81));
        let vs_r0b = Ref::Tmp(TmpId(82));
        let vs_r1b = Ref::Tmp(TmpId(83));
        let vs_r0c = Ref::Tmp(TmpId(84));

        assert_eq!(fn_.blks.len(), 5);
        let b_reg = fn_.blks[b0].s1.unwrap();
        let b_stk = fn_.blks[b0].s2.unwrap();
        let b_join = fn_.blks[b_reg].s1.unwrap();
        assert_eq!(fn_.blks[b_stk].s1, Some(b_join));
        assert_eq!(fn_.blks[b_join].s1, Some(b1));
        assert_eq!(fn_.rpo, vec![b0, b_stk, b_reg, b_join, b1]);

        assert_eq!(fn_.blks[b0].jmp, Jmp::new(JmpKind::Jnz, b_r1));
        assert_eq!(
            fn_.blks[b0].ins,
            vec![
                Ins::new(Op::Copy, ValCls::Kd, f0, xmm0, Ref::None),
                Ins::new(Op::Storew, ValCls::Kw, Ref::None, c0, ap),
                Ins::new(Op::Add, ValCls::Kl, vs_r0c, ap, c4),
                Ins::new(Op::Storew, ValCls::Kw, Ref::None, c64, vs_r0c),
                Ins::new(Op::Add, ValCls::Kl, vs_r0b, ap, c8),
                Ins::new(Op::Add, ValCls::Kl, vs_r1b, rbp, c16),
                Ins::new(Op::Storel, ValCls::Kw, Ref::None, vs_r1b, vs_r0b),
                Ins::new(Op::Add, ValCls::Kl, vs_r0a, ap, c16),
                Ins::new(Op::Add, ValCls::Kl, vs_r1a, rbp, c_m176),
                Ins::new(Op::Storel, ValCls::Kw, Ref::None, vs_r1a, vs_r0a),
                Ins::new(Op::Add, ValCls::Kl, b_r0, ap, c4),
                Ins::new(Op::Loadsw, ValCls::Kl, nr, b_r0, Ref::None),
                Ins::new(Op::Cultw, ValCls::Kw, b_r1, nr, c176),
            ]
        );
        assert_eq!(
            fn_.blks[b_reg].ins,
            vec![
                Ins::new(Op::Add, ValCls::Kl, breg_r0l, ap, c16),
                Ins::new(Op::Load, ValCls::Kl, breg_r1b, breg_r0l, Ref::None),
                Ins::new(Op::Add, ValCls::Kl, lreg, breg_r1b, nr),
                Ins::new(Op::Add, ValCls::Kw, breg_r0w, nr, c16),
                Ins::new(Op::Add, ValCls::Kl, breg_r1a, ap, c4),
                Ins::new(Op::Storew, ValCls::Kw, Ref::None, breg_r0w, breg_r1a),
            ]
        );
        assert_eq!(
            fn_.blks[b_stk].ins,
            vec![
                Ins::new(Op::Add, ValCls::Kl, bstk_r0, ap, c8),
                Ins::new(Op::Load, ValCls::Kl, lstk, bstk_r0, Ref::None),
                Ins::new(Op::Add, ValCls::Kl, bstk_r1, lstk, c8),
                Ins::new(Op::Storel, ValCls::Kw, Ref::None, bstk_r1, bstk_r0),
            ]
        );
        assert_eq!(
            fn_.blks[b_join].phis,
            vec![Phi {
                to: loc,
                cls: ValCls::Kl,
                args: vec![(b_stk, lstk), (b_reg, lreg)],
            }]
        );
        assert_eq!(
            fn_.blks[b_join].ins,
            vec![Ins::new(Op::Load, ValCls::Kd, out, loc, Ref::None)]
        );
        assert_eq!(fn_.blks[b_join].jmp, Jmp::new(JmpKind::Jmp, Ref::None));
        assert_eq!(
            fn_.blks[b1].phis,
            vec![Phi {
                to: merged,
                cls: ValCls::Kd,
                args: vec![(b_join, out)],
            }]
        );
        assert_eq!(
            fn_.blks[b1].ins,
            vec![Ins::new(Op::Copy, ValCls::Kd, xmm0, merged, Ref::None)]
        );
        assert_eq!(fn_.blks[b1].jmp, Jmp::new(JmpKind::Ret0, Ref::Call(1 << 2)));
    }

    #[test]
    fn amd64_orphaned_arg_rejected() {
        let types: IndexVec<TypId, Typ> = IndexVec::new();

        let make_stray = |target: &dyn TargetSpec, op: Op| -> Fn {
            let mut fn_ = Fn::new("stray_arg", Lnk::default());
            fn_.bind_target_regs(target.reg_info());
            let b0 = fn_.blks.push(Blk::new("start"));
            fn_.start = b0;
            fn_.rpo = vec![b0];
            let v = Ref::Con(fn_.get_con(7));
            fn_.blks[b0].ins = vec![Ins::new(op, ValCls::Kw, Ref::None, v, Ref::None)];
            fn_.blks[b0].jmp = Jmp::new(JmpKind::Ret0, Ref::None);
            fn_
        };

        let mut fn_sysv_arg = make_stray(&Amd64Sysv, Op::Arg);
        assert_internal_err(
            sysv::abi1(&mut fn_sysv_arg, &types, None, None).unwrap_err(),
            "amd64_sysv",
            "stray Arg without call",
        );

        let mut fn_sysv_argv = make_stray(&Amd64Sysv, Op::Argv);
        assert_internal_err(
            sysv::abi1(&mut fn_sysv_argv, &types, None, None).unwrap_err(),
            "amd64_sysv",
            "stray Argv without call",
        );

        let mut fn_win_arg = make_stray(&Amd64Win, Op::Arg);
        assert_internal_err(
            winabi::abi1(&mut fn_win_arg, &types, None, None).unwrap_err(),
            "amd64_win",
            "stray Arg without call",
        );

        let mut fn_win_argv = make_stray(&Amd64Win, Op::Argv);
        assert_internal_err(
            winabi::abi1(&mut fn_win_argv, &types, None, None).unwrap_err(),
            "amd64_win",
            "stray Argv without call",
        );
    }
}

#[cfg(test)]
mod isel_emit {
    use std::io::Write;
    use std::process::{Command, Stdio};

    use qbe_ir::{
        Addr, Align, Blk, Cls, CompileError, Con, EmitContext, Fn, IndexVec, Ins, Jmp, JmpKind,
        Lnk, Op, Phi, Ref, Sym, SymKind, TargetKind, TargetSpec, Typ, TypId, ValCls,
    };
    use qbe_opt::{fillcfg, fillcost, filllive, fillloop, filluse, rega, simpl, simpljmp, spill};
    use tempfile::tempdir;

    use crate::amd64::addr_match::{amatch, build_def_table};
    use crate::amd64::{Amd64Apple, Amd64Sysv, Amd64Win};
    use crate::{Target, TargetBackend};

    fn make_fn(name: &str, target: &impl TargetSpec) -> Fn {
        let mut fn_ = Fn::new(name, Lnk::default());
        fn_.bind_target_regs(target.reg_info());
        fn_
    }

    fn run_backend_pipeline<T: TargetBackend>(
        target: &T,
        fn_: &mut Fn,
        types: &IndexVec<TypId, Typ>,
        emit_ctx: &mut EmitContext,
    ) -> Result<String, CompileError> {
        target.abi0(fn_, None)?;
        let cfg = fillcfg(fn_, None);
        let _ = filluse(fn_, &cfg);
        target.abi1(fn_, types, None, None)?;
        simpl(fn_);
        let cfg = fillcfg(fn_, None);
        let mut uses = filluse(fn_, &cfg);
        target.isel(fn_, &mut uses, emit_ctx, None)?;
        let cfg = fillcfg(fn_, None);
        let mut live = filllive(fn_, &cfg, target, None);
        let mut loops = fillloop(fn_, &cfg);
        fillcost(fn_, &cfg, &loops, &mut live, None);
        let reg_live = spill(fn_, &cfg, live, &loops, target, None)?;
        rega(fn_, &cfg, &mut loops, reg_live, target, None)?;
        let cfg = fillcfg(fn_, Some(&loops));
        simpljmp(fn_, &cfg, &mut loops);
        let cfg = fillcfg(fn_, Some(&loops));
        let mut out = Vec::new();
        target.emit_fn(fn_, &cfg, emit_ctx, &mut out)?;
        Ok(String::from_utf8(out).expect("valid utf-8 assembly"))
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
    fn amd64_win_rejects_sext_call_and_tls() {
        assert_eq!(
            Target::from_kind(TargetKind::Amd64Sysv).unwrap(),
            Target::Amd64Sysv(Amd64Sysv)
        );
        assert_eq!(
            Target::from_kind(TargetKind::Amd64Apple).unwrap(),
            Target::Amd64Apple(Amd64Apple)
        );
        assert_eq!(
            Target::from_kind(TargetKind::Amd64Win).unwrap(),
            Target::Amd64Win(Amd64Win)
        );

        let types: IndexVec<TypId, Typ> = IndexVec::new();
        let assert_win_unsupported = |err: CompileError| match err {
            CompileError::UnsupportedTargetFeature { target, feature } => {
                assert_eq!(target, "amd64_win");
                assert_eq!(feature, "extern/thread unsupported on amd64_win");
            }
            other => panic!("expected UnsupportedTargetFeature, got {other:?}"),
        };

        [SymKind::Ext, SymKind::Thr, SymKind::ExtThr]
            .into_iter()
            .for_each(|kind| {
                let mut emit_ctx = EmitContext::new(TargetKind::Amd64Win);
                let sym = emit_ctx.interner.intern("extfn");
                let mut fn_ = make_fn("call_bad", &Amd64Win);
                fn_.leaf = false;
                let b0 = fn_.blks.push(Blk::new("start"));
                fn_.start = b0;
                let callee = Ref::Con(fn_.new_con(Con::addr(Sym { kind, id: sym }, 0)));
                let res = Ref::Tmp(fn_.new_tmp(Some("r"), Cls::Kw));
                fn_.blks[b0].ins = vec![Ins::new(Op::Call, ValCls::Kw, res, callee, Ref::None)];
                fn_.blks[b0].jmp = Jmp::new(JmpKind::Retw, res);
                let err =
                    run_backend_pipeline(&Amd64Win, &mut fn_, &types, &mut emit_ctx).unwrap_err();
                assert_win_unsupported(err);
            });

        [SymKind::Ext, SymKind::Thr, SymKind::ExtThr]
            .into_iter()
            .for_each(|kind| {
                let mut emit_ctx = EmitContext::new(TargetKind::Amd64Win);
                let sym = emit_ctx.interner.intern("extvar");
                let mut fn_ = make_fn("addr_bad", &Amd64Win);
                let b0 = fn_.blks.push(Blk::new("start"));
                fn_.start = b0;
                let c_addr = Ref::Con(fn_.new_con(Con::addr(Sym { kind, id: sym }, 0)));
                let r = Ref::Tmp(fn_.new_tmp(Some("p"), Cls::Kl));
                fn_.blks[b0].ins = vec![Ins::new(Op::Copy, ValCls::Kl, r, c_addr, Ref::None)];
                fn_.blks[b0].jmp = Jmp::new(JmpKind::Retl, r);
                let err =
                    run_backend_pipeline(&Amd64Win, &mut fn_, &types, &mut emit_ctx).unwrap_err();
                assert_win_unsupported(err);
            });

        let mut emit_ctx = EmitContext::new(TargetKind::Amd64Win);
        let sym = emit_ctx.interner.intern("tlsvar");
        let mut fn_load_thr = make_fn("load_thr", &Amd64Win);
        let b0 = fn_load_thr.blks.push(Blk::new("start"));
        fn_load_thr.start = b0;
        let c_thr = Ref::Con(fn_load_thr.new_con(Con::addr(
            Sym {
                kind: SymKind::Thr,
                id: sym,
            },
            0,
        )));
        let v = Ref::Tmp(fn_load_thr.new_tmp(Some("v"), Cls::Kw));
        fn_load_thr.blks[b0].ins = vec![Ins::new(Op::Loadsw, ValCls::Kw, v, c_thr, Ref::None)];
        fn_load_thr.blks[b0].jmp = Jmp::new(JmpKind::Retw, v);
        let err =
            run_backend_pipeline(&Amd64Win, &mut fn_load_thr, &types, &mut emit_ctx).unwrap_err();
        assert_win_unsupported(err);
    }

    #[test]
    fn amd64_addr_match_all_5_patterns() {
        let mut emit_ctx = EmitContext::new(TargetKind::Amd64Sysv);
        let sym1 = emit_ctx.interner.intern("sym1");
        let sym2 = emit_ctx.interner.intern("sym2");

        let mut fn_ = make_fn("addr_patterns", &Amd64Sysv);
        let base_id = fn_.new_tmp(Some("base"), Cls::Kl);
        let idx_id = fn_.new_tmp(Some("idx"), Cls::Kl);
        let slot_a = fn_.new_tmp(Some("slot_a"), Cls::Kl);
        let slot_b = fn_.new_tmp(Some("slot_b"), Cls::Kl);
        fn_.tmps[slot_a].slot = Some(2);
        fn_.tmps[slot_b].slot = Some(4);

        let base = Ref::Tmp(base_id);
        let idx = Ref::Tmp(idx_id);
        let sa = Ref::Tmp(slot_a);
        let sb = Ref::Tmp(slot_b);

        let c2 = Ref::Con(fn_.get_con(2));
        let c3 = Ref::Con(fn_.get_con(3));
        let c4 = Ref::Con(fn_.get_con(4));
        let c8 = Ref::Con(fn_.get_con(8));
        let c12 = Ref::Con(fn_.get_con(12));
        let c16 = Ref::Con(fn_.get_con(16));
        let c24 = Ref::Con(fn_.get_con(24));
        let cs1 = Ref::Con(fn_.new_con(Con::addr(
            Sym {
                kind: SymKind::Glo,
                id: sym1,
            },
            0,
        )));
        let cs2 = Ref::Con(fn_.new_con(Con::addr(
            Sym {
                kind: SymKind::Glo,
                id: sym2,
            },
            0,
        )));

        let t_mul4 = Ref::Tmp(fn_.new_tmp(Some("mul4"), Cls::Kl));
        let t_bis4 = Ref::Tmp(fn_.new_tmp(Some("bis4"), Cls::Kl));
        let t_pobis = Ref::Tmp(fn_.new_tmp(Some("pobis"), Cls::Kl));

        let t_bi = Ref::Tmp(fn_.new_tmp(Some("bi"), Cls::Kl));
        let t_pobi1 = Ref::Tmp(fn_.new_tmp(Some("pobi1"), Cls::Kl));

        let t_mul8 = Ref::Tmp(fn_.new_tmp(Some("mul8"), Cls::Kl));
        let t_pbis = Ref::Tmp(fn_.new_tmp(Some("pbis"), Cls::Kl));

        let t_mul2 = Ref::Tmp(fn_.new_tmp(Some("mul2"), Cls::Kl));
        let t_pois = Ref::Tmp(fn_.new_tmp(Some("pois"), Cls::Kl));

        let t_pbi1 = Ref::Tmp(fn_.new_tmp(Some("pbi1"), Cls::Kl));

        let t_b8 = Ref::Tmp(fn_.new_tmp(Some("b8"), Cls::Kl));
        let t_b24 = Ref::Tmp(fn_.new_tmp(Some("b24"), Cls::Kl));
        let t_i3 = Ref::Tmp(fn_.new_tmp(Some("i3"), Cls::Kl));
        let t_i3_4 = Ref::Tmp(fn_.new_tmp(Some("i3_4"), Cls::Kl));
        let t_fold = Ref::Tmp(fn_.new_tmp(Some("fold"), Cls::Kl));

        let t_slot_swap = Ref::Tmp(fn_.new_tmp(Some("slot_swap"), Cls::Kl));
        let t_slot_mul2 = Ref::Tmp(fn_.new_tmp(Some("slot_mul2"), Cls::Kl));
        let t_slot_scaled = Ref::Tmp(fn_.new_tmp(Some("slot_scaled"), Cls::Kl));
        let t_dual_slot = Ref::Tmp(fn_.new_tmp(Some("dual_slot"), Cls::Kl));

        let t_s2_b = Ref::Tmp(fn_.new_tmp(Some("s2_b"), Cls::Kl));
        let t_dual_sym = Ref::Tmp(fn_.new_tmp(Some("dual_sym"), Cls::Kl));

        let t_shl2 = Ref::Tmp(fn_.new_tmp(Some("shl2"), Cls::Kl));
        let t_add_shl = Ref::Tmp(fn_.new_tmp(Some("add_shl"), Cls::Kl));

        let ins = vec![
            Ins::new(Op::Mul, ValCls::Kl, t_mul4, idx, c4),
            Ins::new(Op::Add, ValCls::Kl, t_bis4, base, t_mul4),
            Ins::new(Op::Add, ValCls::Kl, t_pobis, c16, t_bis4),
            Ins::new(Op::Add, ValCls::Kl, t_bi, base, idx),
            Ins::new(Op::Add, ValCls::Kl, t_pobi1, c12, t_bi),
            Ins::new(Op::Mul, ValCls::Kl, t_mul8, idx, c8),
            Ins::new(Op::Add, ValCls::Kl, t_pbis, base, t_mul8),
            Ins::new(Op::Mul, ValCls::Kl, t_mul2, idx, c2),
            Ins::new(Op::Add, ValCls::Kl, t_pois, c24, t_mul2),
            Ins::new(Op::Add, ValCls::Kl, t_pbi1, base, idx),
            Ins::new(Op::Add, ValCls::Kl, t_b8, base, c8),
            Ins::new(Op::Add, ValCls::Kl, t_b24, t_b8, c16),
            Ins::new(Op::Add, ValCls::Kl, t_i3, idx, c3),
            Ins::new(Op::Mul, ValCls::Kl, t_i3_4, t_i3, c4),
            Ins::new(Op::Add, ValCls::Kl, t_fold, t_b24, t_i3_4),
            Ins::new(Op::Add, ValCls::Kl, t_slot_swap, base, sa),
            Ins::new(Op::Mul, ValCls::Kl, t_slot_mul2, sa, c2),
            Ins::new(Op::Add, ValCls::Kl, t_slot_scaled, base, t_slot_mul2),
            Ins::new(Op::Add, ValCls::Kl, t_dual_slot, sa, sb),
            Ins::new(Op::Add, ValCls::Kl, t_s2_b, cs2, base),
            Ins::new(Op::Add, ValCls::Kl, t_dual_sym, cs1, t_s2_b),
            Ins::new(Op::Shl, ValCls::Kl, t_shl2, idx, c2),
            Ins::new(Op::Add, ValCls::Kl, t_add_shl, base, t_shl2),
        ];

        let defs = build_def_table(&ins, fn_.tmps.len());

        let mut a = Addr::default();
        assert!(amatch(&mut a, &defs, t_pobis, &fn_));
        assert_eq!(
            a,
            Addr {
                offset: Con::int(16),
                base,
                index: idx,
                scale: 4,
            }
        );

        let mut a = Addr::default();
        assert!(amatch(&mut a, &defs, t_pobi1, &fn_));
        assert_eq!(
            a,
            Addr {
                offset: Con::int(12),
                base,
                index: idx,
                scale: 1,
            }
        );

        let mut a = Addr::default();
        assert!(amatch(&mut a, &defs, t_pbis, &fn_));
        assert_eq!(
            a,
            Addr {
                offset: Con::Undef,
                base,
                index: idx,
                scale: 8,
            }
        );

        let mut a = Addr::default();
        assert!(amatch(&mut a, &defs, t_pois, &fn_));
        assert_eq!(
            a,
            Addr {
                offset: Con::int(24),
                base: Ref::None,
                index: idx,
                scale: 2,
            }
        );

        let mut a = Addr::default();
        assert!(amatch(&mut a, &defs, t_pbi1, &fn_));
        assert_eq!(
            a,
            Addr {
                offset: Con::Undef,
                base,
                index: idx,
                scale: 1,
            }
        );

        let mut a = Addr::default();
        assert!(amatch(&mut a, &defs, t_fold, &fn_));
        assert_eq!(
            a,
            Addr {
                offset: Con::int(36),
                base,
                index: idx,
                scale: 4,
            }
        );

        let mut a = Addr::default();
        assert!(amatch(&mut a, &defs, t_slot_swap, &fn_));
        assert_eq!(
            a,
            Addr {
                offset: Con::Undef,
                base: Ref::Slot(2),
                index: base,
                scale: 1,
            }
        );

        let mut a = Addr::default();
        assert!(!amatch(&mut a, &defs, t_slot_scaled, &fn_));

        let mut a = Addr::default();
        assert!(!amatch(&mut a, &defs, t_dual_slot, &fn_));

        let mut a = Addr::default();
        assert!(!amatch(&mut a, &defs, t_dual_sym, &fn_));

        let mut a = Addr::default();
        assert!(amatch(&mut a, &defs, t_add_shl, &fn_));
        assert_eq!(
            a,
            Addr {
                offset: Con::Undef,
                base,
                index: t_shl2,
                scale: 1,
            }
        );
    }

    #[test]
    fn amd64_sysv_dark_ssa_and_align_gt_16_e2e() {
        let mut types: IndexVec<TypId, Typ> = IndexVec::new();
        let magic_tid = types.push(Typ::dark("magic".into(), Align::BYTE, 0));

        let mut emit_ctx = EmitContext::new(TargetKind::Amd64Sysv);
        let sym_ret = emit_ctx.interner.intern("ret");
        let sym_test = emit_ctx.interner.intern("test");

        let mut fn_ = make_fn("test", &Amd64Sysv);
        fn_.lnk.export = true;
        fn_.leaf = false;
        let b_start = fn_.blks.push(Blk::new("start"));
        let b_cal = fn_.blks.push(Blk::new("cal"));
        let b_fin = fn_.blks.push(Blk::new("fin"));
        fn_.start = b_start;

        let p = Ref::Tmp(fn_.new_tmp(Some("p"), Cls::Kl));
        let p1 = Ref::Tmp(fn_.new_tmp(Some("p1"), Cls::Kl));
        let r1 = Ref::Tmp(fn_.new_tmp(Some("r1"), Cls::Kl));
        let r2 = Ref::Tmp(fn_.new_tmp(Some("r2"), Cls::Kl));
        let c = Ref::Tmp(fn_.new_tmp(Some("c"), Cls::Kw));
        let c_m8 = Ref::Con(fn_.get_con(-8));
        let c_ret = Ref::Con(fn_.new_con(Con::addr(
            Sym {
                kind: SymKind::Glo,
                id: sym_ret,
            },
            0,
        )));
        let c_test = Ref::Con(fn_.new_con(Con::addr(
            Sym {
                kind: SymKind::Glo,
                id: sym_test,
            },
            0,
        )));

        fn_.blks[b_start].ins = vec![
            Ins::new(Op::Parc, ValCls::Kl, p, Ref::Type(magic_tid), Ref::None),
            Ins::new(Op::Load, ValCls::Kl, r1, c_ret, Ref::None),
            Ins::new(Op::Add, ValCls::Kl, p1, p, c_m8),
            Ins::new(Op::Load, ValCls::Kl, r2, p1, Ref::None),
            Ins::new(Op::Storel, ValCls::Kw, Ref::None, r2, c_ret),
            Ins::new(Op::Ceql, ValCls::Kw, c, r1, r2),
        ];
        fn_.blks[b_start].jmp = Jmp::new(JmpKind::Jnz, c);
        fn_.blks[b_start].s1 = Some(b_fin);
        fn_.blks[b_start].s2 = Some(b_cal);

        let dummy = Ref::Tmp(fn_.new_tmp(Some("i"), Cls::Kw));
        fn_.blks[b_cal].ins = vec![Ins::new(Op::Call, ValCls::Kw, dummy, c_test, Ref::None)];
        fn_.blks[b_cal].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        fn_.blks[b_cal].s1 = Some(b_fin);

        fn_.blks[b_fin].jmp = Jmp::new(JmpKind::Ret0, Ref::None);

        let asm = run_backend_pipeline(&Amd64Sysv, &mut fn_, &types, &mut emit_ctx).unwrap();
        assert_eq!(emit_ctx.bb_id_base, 3);
        assert_eq!(
            asm,
            concat!(
                ".text\n",
                ".globl test\n",
                "test:\n",
                "\tendbr64\n",
                "\tpushq %rbp\n",
                "\tmovq %rsp, %rbp\n",
                "\tmovq ret(%rip), %rcx\n",
                "\tmovq 8(%rbp), %rax\n",
                "\tmovq %rax, ret(%rip)\n",
                "\tcmpq %rax, %rcx\n",
                "\tjz .Lbb2\n",
                "\tcallq test\n",
                ".Lbb2:\n",
                "\tleave\n",
                "\tret\n",
                ".type test, @function\n",
                ".size test, .-test\n",
            )
        );

        let obj = run_clang_assemble("x86_64-unknown-linux-gnu", &asm);
        assert_eq!(&obj[0..4], b"\x7fELF");
        assert_eq!(obj[4], 2);
        assert_eq!(u16::from_le_bytes([obj[18], obj[19]]), 62);

        let target = Target::from_kind(TargetKind::Amd64Sysv).unwrap();
        let align32_tid = types.push(Typ::dark("over32".into(), Align::from_log2(5).unwrap(), 32));
        let mut fn_over = make_fn("bad_align", &target);
        let ob0 = fn_over.blks.push(Blk::new("start"));
        fn_over.start = ob0;
        fn_over.rpo = vec![ob0];
        let op = Ref::Tmp(fn_over.new_tmp(Some("p"), Cls::Kl));
        fn_over.blks[ob0].ins = vec![Ins::new(
            Op::Parc,
            ValCls::Kl,
            op,
            Ref::Type(align32_tid),
            Ref::None,
        )];
        fn_over.blks[ob0].jmp = Jmp::new(JmpKind::Ret0, Ref::None);
        match target.abi1(&mut fn_over, &types, None, None).unwrap_err() {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "amd64_sysv");
                assert_eq!(message, "sysv abi requires alignments of 16 or less");
            }
            other => panic!("expected InvalidInput, got {other:?}"),
        }
    }

    #[test]
    fn amd64_sysv_apple_win_emit_and_clang_assemble() {
        let types: IndexVec<TypId, Typ> = IndexVec::new();

        let build_combo_fn = |target: &dyn TargetSpec, emit_ctx: &mut EmitContext| -> Fn {
            let helper_sym = emit_ctx.interner.intern("helper");
            let mut fn_ = Fn::new("combo", Lnk::default());
            fn_.bind_target_regs(target.reg_info());
            fn_.lnk.export = true;
            fn_.leaf = false;

            let b_start = fn_.blks.push(Blk::new("start"));
            let b_loop = fn_.blks.push(Blk::new("loop"));
            let b_exit = fn_.blks.push(Blk::new("exit"));
            fn_.start = b_start;

            let n = Ref::Tmp(fn_.new_tmp(Some("n"), Cls::Kw));
            let x = Ref::Tmp(fn_.new_tmp(Some("x"), Cls::Kd));
            let acc_phi = Ref::Tmp(fn_.new_tmp(Some("acc"), Cls::Kw));
            let i_phi = Ref::Tmp(fn_.new_tmp(Some("i"), Cls::Kw));
            let cmp_pos = Ref::Tmp(fn_.new_tmp(Some("cmp"), Cls::Kw));
            let picked = Ref::Tmp(fn_.new_tmp(Some("picked"), Cls::Kw));
            let acc_next = Ref::Tmp(fn_.new_tmp(Some("acc_next"), Cls::Kw));
            let i_next = Ref::Tmp(fn_.new_tmp(Some("i_next"), Cls::Kw));
            let keep = Ref::Tmp(fn_.new_tmp(Some("keep"), Cls::Kw));
            let neg_x = Ref::Tmp(fn_.new_tmp(Some("neg_x"), Cls::Kd));
            let ret_d = Ref::Tmp(fn_.new_tmp(Some("ret_d"), Cls::Kd));

            let c0 = Ref::Con(fn_.get_con(0));
            let c1 = Ref::Con(fn_.get_con(1));
            let c7 = Ref::Con(fn_.get_con(7));
            let c_helper = Ref::Con(fn_.new_con(Con::addr(
                Sym {
                    kind: SymKind::Glo,
                    id: helper_sym,
                },
                0,
            )));

            fn_.blks[b_start].ins = vec![
                Ins::new(Op::Par, ValCls::Kw, n, Ref::None, Ref::None),
                Ins::new(Op::Par, ValCls::Kd, x, Ref::None, Ref::None),
            ];
            fn_.blks[b_start].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
            fn_.blks[b_start].s1 = Some(b_loop);

            fn_.blks[b_loop].phis = vec![
                Phi {
                    to: acc_phi,
                    cls: ValCls::Kw,
                    args: vec![(b_start, c0), (b_loop, acc_next)],
                },
                Phi {
                    to: i_phi,
                    cls: ValCls::Kw,
                    args: vec![(b_start, c0), (b_loop, i_next)],
                },
            ];
            fn_.blks[b_loop].ins = vec![
                Ins::new(Op::Csltw, ValCls::Kw, cmp_pos, i_phi, c7),
                Ins::new(Op::Sel0, ValCls::Kw, Ref::None, cmp_pos, Ref::None),
                Ins::new(Op::Sel1, ValCls::Kw, picked, i_phi, c7),
                Ins::new(Op::Add, ValCls::Kw, acc_next, acc_phi, picked),
                Ins::new(Op::Add, ValCls::Kw, i_next, i_phi, c1),
                Ins::new(Op::Csltw, ValCls::Kw, keep, i_next, n),
            ];
            fn_.blks[b_loop].jmp = Jmp::new(JmpKind::Jnz, keep);
            fn_.blks[b_loop].s1 = Some(b_loop);
            fn_.blks[b_loop].s2 = Some(b_exit);

            fn_.blks[b_exit].ins = vec![
                Ins::new(Op::Neg, ValCls::Kd, neg_x, x, Ref::None),
                Ins::new(Op::Arg, ValCls::Kw, Ref::None, acc_next, Ref::None),
                Ins::new(Op::Arg, ValCls::Kd, Ref::None, neg_x, Ref::None),
                Ins::new(Op::Call, ValCls::Kd, ret_d, c_helper, Ref::None),
            ];
            fn_.blks[b_exit].jmp = Jmp::new(JmpKind::Retd, ret_d);
            fn_
        };

        let mut sysv_ctx = EmitContext::new(TargetKind::Amd64Sysv);
        let mut fn_sysv = build_combo_fn(&Amd64Sysv, &mut sysv_ctx);
        let mut sysv_asm =
            run_backend_pipeline(&Amd64Sysv, &mut fn_sysv, &types, &mut sysv_ctx).unwrap();
        let mut sysv_fin = Vec::new();
        Amd64Sysv.emit_fin(&mut sysv_ctx, &mut sysv_fin).unwrap();
        sysv_asm.push_str(&String::from_utf8(sysv_fin).unwrap());
        assert_eq!(sysv_ctx.bb_id_base, fn_sysv.rpo.len() as u32);

        let mut apple_ctx = EmitContext::new(TargetKind::Amd64Apple);
        let mut fn_apple = build_combo_fn(&Amd64Apple, &mut apple_ctx);
        let mut apple_asm =
            run_backend_pipeline(&Amd64Apple, &mut fn_apple, &types, &mut apple_ctx).unwrap();
        let tls_sym = apple_ctx.interner.intern("tls_sym");
        let ext_sym = apple_ctx.interner.intern("ext_sym");
        let mut fn_apple_tls = make_fn("get_tls_and_ext", &Amd64Apple);
        fn_apple_tls.lnk.export = true;
        fn_apple_tls.leaf = false;
        let tb0 = fn_apple_tls.blks.push(Blk::new("start"));
        fn_apple_tls.start = tb0;
        let c_tls = Ref::Con(fn_apple_tls.new_con(Con::addr(
            Sym {
                kind: SymKind::Thr,
                id: tls_sym,
            },
            0,
        )));
        let c_ext = Ref::Con(fn_apple_tls.new_con(Con::addr(
            Sym {
                kind: SymKind::Ext,
                id: ext_sym,
            },
            0,
        )));
        let t_tls = Ref::Tmp(fn_apple_tls.new_tmp(Some("t"), Cls::Kl));
        let t_ext = Ref::Tmp(fn_apple_tls.new_tmp(Some("e"), Cls::Kl));
        let t_sum = Ref::Tmp(fn_apple_tls.new_tmp(Some("s"), Cls::Kl));
        fn_apple_tls.blks[tb0].ins = vec![
            Ins::new(Op::Copy, ValCls::Kl, t_tls, c_tls, Ref::None),
            Ins::new(Op::Copy, ValCls::Kl, t_ext, c_ext, Ref::None),
            Ins::new(Op::Add, ValCls::Kl, t_sum, t_tls, t_ext),
        ];
        fn_apple_tls.blks[tb0].jmp = Jmp::new(JmpKind::Retl, t_sum);
        apple_asm.push_str(
            &run_backend_pipeline(&Amd64Apple, &mut fn_apple_tls, &types, &mut apple_ctx).unwrap(),
        );
        let mut apple_fin = Vec::new();
        Amd64Apple.emit_fin(&mut apple_ctx, &mut apple_fin).unwrap();
        apple_asm.push_str(&String::from_utf8(apple_fin).unwrap());
        assert_eq!(
            apple_ctx.bb_id_base,
            (fn_apple.rpo.len() + fn_apple_tls.rpo.len()) as u32
        );

        let mut win_ctx = EmitContext::new(TargetKind::Amd64Win);
        let mut fn_win = build_combo_fn(&Amd64Win, &mut win_ctx);
        let mut win_asm =
            run_backend_pipeline(&Amd64Win, &mut fn_win, &types, &mut win_ctx).unwrap();
        let mut win_fin = Vec::new();
        Amd64Win.emit_fin(&mut win_ctx, &mut win_fin).unwrap();
        win_asm.push_str(&String::from_utf8(win_fin).unwrap());
        assert_eq!(win_ctx.bb_id_base, fn_win.rpo.len() as u32);

        let sysv_obj = run_clang_assemble("x86_64-unknown-linux-gnu", &sysv_asm);
        assert_eq!(&sysv_obj[0..4], b"\x7fELF");
        assert_eq!(sysv_obj[4], 2);
        assert_eq!(sysv_obj[5], 1);
        assert_eq!(u16::from_le_bytes([sysv_obj[18], sysv_obj[19]]), 62);

        let apple_obj = run_clang_assemble("x86_64-apple-darwin", &apple_asm);
        assert_eq!(&apple_obj[0..4], &[0xcf, 0xfa, 0xed, 0xfe]);
        assert_eq!(
            u32::from_le_bytes([apple_obj[4], apple_obj[5], apple_obj[6], apple_obj[7]]),
            0x0100_0007
        );

        let win_obj = run_clang_assemble("x86_64-pc-windows-gnu", &win_asm);
        assert_eq!(u16::from_le_bytes([win_obj[0], win_obj[1]]), 0x8664);

        assert_eq!(
            sysv_asm,
            concat!(
                ".text\n",
                ".globl combo\n",
                "combo:\n",
                "\tendbr64\n",
                "\tpushq %rbp\n",
                "\tmovq %rsp, %rbp\n",
                "\tmovl $0, %eax\n",
                "\tmovl $0, %ecx\n",
                ".p2align 4\n",
                ".Lbb2:\n",
                "\tcmpl $7, %eax\n",
                "\tmovl $7, %edx\n",
                "\tcmovl %eax, %edx\n",
                "\taddl %edx, %ecx\n",
                "\taddl $1, %eax\n",
                "\tcmpl %edi, %eax\n",
                "\tjl .Lbb2\n",
                "\tmovl %ecx, %edi\n",
                "\txorpd .Lfp0(%rip), %xmm0\n",
                "\tcallq helper\n",
                "\tleave\n",
                "\tret\n",
                ".type combo, @function\n",
                ".size combo, .-combo\n",
                "/* floating point constants */\n",
                ".section .rodata\n",
                ".p2align 4\n",
                ".Lfp0:\n",
                "\t.quad -9223372036854775808\n",
                "\t.quad 0\n\n",
                ".section .note.GNU-stack,\"\",@progbits\n",
            )
        );
        assert_eq!(
            apple_asm,
            concat!(
                ".text\n",
                ".globl _combo\n",
                "_combo:\n",
                "\tendbr64\n",
                "\tpushq %rbp\n",
                "\tmovq %rsp, %rbp\n",
                "\tmovl $0, %eax\n",
                "\tmovl $0, %ecx\n",
                ".p2align 4\n",
                "Lbb2:\n",
                "\tcmpl $7, %eax\n",
                "\tmovl $7, %edx\n",
                "\tcmovl %eax, %edx\n",
                "\taddl %edx, %ecx\n",
                "\taddl $1, %eax\n",
                "\tcmpl %edi, %eax\n",
                "\tjl Lbb2\n",
                "\tmovl %ecx, %edi\n",
                "\txorpd Lfp0(%rip), %xmm0\n",
                "\tcallq _helper\n",
                "\tleave\n",
                "\tret\n",
                ".text\n",
                ".globl _get_tls_and_ext\n",
                "_get_tls_and_ext:\n",
                "\tendbr64\n",
                "\tpushq %rbp\n",
                "\tmovq %rsp, %rbp\n",
                "\tmovq _tls_sym@tlvp(%rip), %rdi\n",
                "\tmovq (%rdi), %rax\n",
                "\tcallq *%rax\n",
                "\tmovq _ext_sym@gotpcrel(%rip), %rcx\n",
                "\taddq %rcx, %rax\n",
                "\tleave\n",
                "\tret\n",
                "/* floating point constants */\n",
                ".section __TEXT,__literal16,16byte_literals\n",
                ".p2align 4\n",
                "Lfp0:\n",
                "\t.quad -9223372036854775808\n",
                "\t.quad 0\n\n",
            )
        );
        assert_eq!(
            win_asm,
            concat!(
                ".text\n",
                ".globl combo\n",
                "combo:\n",
                "\tendbr64\n",
                "\tpushq %rbp\n",
                "\tmovq %rsp, %rbp\n",
                "\tsubq $8, %rsp\n",
                "\tpushq %rsi\n",
                "\tmovl $0, %eax\n",
                "\tmovl $0, %edx\n",
                "Lbb2:\n",
                "\tcmpl $7, %eax\n",
                "\tmovl $7, %esi\n",
                "\tcmovl %eax, %esi\n",
                "\taddl %esi, %edx\n",
                "\taddl $1, %eax\n",
                "\tcmpl %ecx, %eax\n",
                "\tjl Lbb2\n",
                "\tmovl %edx, %ecx\n",
                "\txorpd Lfp0(%rip), %xmm1\n",
                "\tsubq $32, %rsp\n",
                "\tcallq helper\n",
                "\tsubq $-32, %rsp\n",
                "\tpopq %rsi\n",
                "\tleave\n",
                "\tret\n",
                "/* floating point constants */\n",
                ".section .rodata\n",
                ".p2align 4\n",
                "Lfp0:\n",
                "\t.quad -9223372036854775808\n",
                "\t.quad 0\n\n",
            )
        );
    }

    #[test]
    fn amd64_isel_fast_alloc_salign_overflow_and_sysv_relocs() {
        use qbe_ir::{DebugFlags, DebugSink, MAX_ALLOC_BYTES, print_fn};

        let mut emit_ctx = EmitContext::new(TargetKind::Amd64Sysv);
        let mut fn_al = make_fn("fast_allocs", &Amd64Sysv);
        let b0 = fn_al.blks.push(Blk::new("start"));
        fn_al.start = b0;
        let a4 = fn_al.new_tmp(Some("a4"), Cls::Kl);
        let a8 = fn_al.new_tmp(Some("a8"), Cls::Kl);
        let a16 = fn_al.new_tmp(Some("a16"), Cls::Kl);
        let c5 = Ref::Con(fn_al.get_con(5));
        let c9 = Ref::Con(fn_al.get_con(9));
        let c17 = Ref::Con(fn_al.get_con(17));
        fn_al.blks[b0].ins = vec![
            Ins::new(Op::Alloc4, ValCls::Kl, Ref::Tmp(a4), c5, Ref::None),
            Ins::new(Op::Alloc8, ValCls::Kl, Ref::Tmp(a8), c9, Ref::None),
            Ins::new(Op::Alloc16, ValCls::Kl, Ref::Tmp(a16), c17, Ref::None),
        ];
        fn_al.blks[b0].jmp = Jmp::new(JmpKind::Ret0, Ref::Call(0));
        let cfg = fillcfg(&mut fn_al, None);
        let mut uses = filluse(&mut fn_al, &cfg);
        let mut dbg_buf = Vec::new();
        {
            let mut sink = DebugSink {
                flags: DebugFlags::I,
                out: &mut dbg_buf,
            };
            Amd64Sysv
                .isel(&mut fn_al, &mut uses, &mut emit_ctx, Some(&mut sink))
                .unwrap();
        }
        assert_eq!(fn_al.tmps[a4].slot, Some(0));
        assert_eq!(fn_al.tmps[a8].slot, Some(2));
        assert_eq!(fn_al.tmps[a16].slot, Some(6));
        assert_eq!(fn_al.slot, 14);
        assert_eq!(fn_al.salign, Align::ALIGN16);
        let mut expected_dbg = Vec::new();
        writeln!(&mut expected_dbg, "\n> After instruction selection:").unwrap();
        print_fn(&fn_al, &emit_ctx.interner, &mut expected_dbg).unwrap();
        assert_eq!(
            String::from_utf8(dbg_buf).unwrap(),
            String::from_utf8(expected_dbg).unwrap()
        );

        let mut fn_oob = make_fn("oob_alloc", &Amd64Sysv);
        let ob0 = fn_oob.blks.push(Blk::new("start"));
        fn_oob.start = ob0;
        let t_oob = fn_oob.new_tmp(Some("p"), Cls::Kl);
        let c_oob = Ref::Con(fn_oob.get_con(MAX_ALLOC_BYTES as i64));
        fn_oob.blks[ob0].ins = vec![Ins::new(
            Op::Alloc16,
            ValCls::Kl,
            Ref::Tmp(t_oob),
            c_oob,
            Ref::None,
        )];
        fn_oob.blks[ob0].jmp = Jmp::new(JmpKind::Ret0, Ref::Call(0));
        let oob_cfg = fillcfg(&mut fn_oob, None);
        let mut oob_uses = filluse(&mut fn_oob, &oob_cfg);
        match Amd64Sysv
            .isel(&mut fn_oob, &mut oob_uses, &mut emit_ctx, None)
            .unwrap_err()
        {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "oob_alloc");
                assert_eq!(message, format!("invalid alloc size {MAX_ALLOC_BYTES}"));
            }
            other => panic!("expected InvalidInput, got {other:?}"),
        }

        let mut fn_cum = make_fn("cum_alloc", &Amd64Sysv);
        fn_cum.slot = i32::MAX - 2;
        let cb0 = fn_cum.blks.push(Blk::new("start"));
        fn_cum.start = cb0;
        let t_cum = fn_cum.new_tmp(Some("p"), Cls::Kl);
        let c16 = Ref::Con(fn_cum.get_con(16));
        fn_cum.blks[cb0].ins = vec![Ins::new(
            Op::Alloc16,
            ValCls::Kl,
            Ref::Tmp(t_cum),
            c16,
            Ref::None,
        )];
        fn_cum.blks[cb0].jmp = Jmp::new(JmpKind::Ret0, Ref::Call(0));
        let cum_cfg = fillcfg(&mut fn_cum, None);
        let mut cum_uses = filluse(&mut fn_cum, &cum_cfg);
        match Amd64Sysv
            .isel(&mut fn_cum, &mut cum_uses, &mut emit_ctx, None)
            .unwrap_err()
        {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "cum_alloc");
                assert_eq!(message, "alloc too large");
            }
            other => panic!("expected InvalidInput, got {other:?}"),
        }

        let types: IndexVec<TypId, Typ> = IndexVec::new();
        let mut sysv_ctx = EmitContext::new(TargetKind::Amd64Sysv);
        let sym_extfn = sysv_ctx.interner.intern("extfn");
        let sym_extv = sysv_ctx.interner.intern("extv");
        let sym_thrv = sysv_ctx.interner.intern("thrv");
        let sym_ethrv = sysv_ctx.interner.intern("ethrv");
        let mut fn_rel = make_fn("sysv_relocs", &Amd64Sysv);
        fn_rel.lnk.export = true;
        fn_rel.leaf = false;
        let rb0 = fn_rel.blks.push(Blk::new("start"));
        fn_rel.start = rb0;
        let p_f = Ref::Tmp(fn_rel.new_tmp(Some("f"), Cls::Ks));
        let neg_f = Ref::Tmp(fn_rel.new_tmp(Some("nf"), Cls::Ks));
        let t_ext = Ref::Tmp(fn_rel.new_tmp(Some("te"), Cls::Kl));
        let t_thr = Ref::Tmp(fn_rel.new_tmp(Some("tt"), Cls::Kl));
        let t_ethr = Ref::Tmp(fn_rel.new_tmp(Some("tet"), Cls::Kl));
        let t_s1 = Ref::Tmp(fn_rel.new_tmp(Some("s1"), Cls::Kl));
        let t_s2 = Ref::Tmp(fn_rel.new_tmp(Some("s2"), Cls::Kl));
        let t_ret = Ref::Tmp(fn_rel.new_tmp(Some("rv"), Cls::Kl));
        let c_extfn = Ref::Con(fn_rel.new_con(Con::addr(
            Sym {
                kind: SymKind::Ext,
                id: sym_extfn,
            },
            0,
        )));
        let c_extv = Ref::Con(fn_rel.new_con(Con::addr(
            Sym {
                kind: SymKind::Ext,
                id: sym_extv,
            },
            0,
        )));
        let c_thrv = Ref::Con(fn_rel.new_con(Con::addr(
            Sym {
                kind: SymKind::Thr,
                id: sym_thrv,
            },
            0,
        )));
        let c_ethrv = Ref::Con(fn_rel.new_con(Con::addr(
            Sym {
                kind: SymKind::ExtThr,
                id: sym_ethrv,
            },
            0,
        )));
        fn_rel.blks[rb0].ins = vec![
            Ins::new(Op::Par, ValCls::Ks, p_f, Ref::None, Ref::None),
            Ins::new(Op::Neg, ValCls::Ks, neg_f, p_f, Ref::None),
            Ins::new(Op::Copy, ValCls::Kl, t_ext, c_extv, Ref::None),
            Ins::new(Op::Copy, ValCls::Kl, t_thr, c_thrv, Ref::None),
            Ins::new(Op::Copy, ValCls::Kl, t_ethr, c_ethrv, Ref::None),
            Ins::new(Op::Add, ValCls::Kl, t_s1, t_ext, t_thr),
            Ins::new(Op::Add, ValCls::Kl, t_s2, t_s1, t_ethr),
            Ins::new(Op::Arg, ValCls::Kl, Ref::None, t_s2, Ref::None),
            Ins::new(Op::Arg, ValCls::Ks, Ref::None, neg_f, Ref::None),
            Ins::new(Op::Call, ValCls::Kl, t_ret, c_extfn, Ref::None),
        ];
        fn_rel.blks[rb0].jmp = Jmp::new(JmpKind::Retl, t_ret);

        let mut asm = run_backend_pipeline(&Amd64Sysv, &mut fn_rel, &types, &mut sysv_ctx).unwrap();
        let mut fin = Vec::new();
        Amd64Sysv.emit_fin(&mut sysv_ctx, &mut fin).unwrap();
        asm.push_str(&String::from_utf8(fin).unwrap());
        assert_eq!(
            asm,
            concat!(
                ".text\n",
                ".globl sysv_relocs\n",
                "sysv_relocs:\n",
                "\tendbr64\n",
                "\tpushq %rbp\n",
                "\tmovq %rsp, %rbp\n",
                "\txorps .Lfp0(%rip), %xmm0\n",
                "\tmovq extv@gotpcrel(%rip), %rax\n",
                "\tmovq %fs:0, %rcx\n",
                "\tleaq thrv@tpoff(%rcx), %rcx\n",
                "\tmovq %rcx, %rdx\n",
                "\tmovq %fs:0, %rcx\n",
                "\taddq ethrv@gottpoff(%rip), %rcx\n",
                "\taddq %rdx, %rax\n",
                "\tmovq %rax, %rdi\n",
                "\taddq %rcx, %rdi\n",
                "\tcallq extfn@plt\n",
                "\tleave\n",
                "\tret\n",
                ".type sysv_relocs, @function\n",
                ".size sysv_relocs, .-sysv_relocs\n",
                "/* floating point constants */\n",
                ".section .rodata\n",
                ".p2align 4\n",
                ".Lfp0:\n",
                "\t.quad 2147483648\n",
                "\t.quad 0\n\n",
                ".section .note.GNU-stack,\"\",@progbits\n",
            )
        );
        let obj = run_clang_assemble("x86_64-unknown-linux-gnu", &asm);
        assert_eq!(&obj[0..4], b"\x7fELF");
        assert_eq!(obj[4], 2);
        assert_eq!(u16::from_le_bytes([obj[18], obj[19]]), 62);

        let compile_sym_plus_reg = |target: &Target| -> String {
            let mut ctx = EmitContext::new(target.kind());
            let sym_a = ctx.interner.intern("a");
            let mut f = Fn::new("f0", Lnk::default());
            f.bind_target_regs(target.reg_info());
            f.lnk.export = true;
            let b = f.blks.push(Blk::new("start"));
            f.start = b;
            let o = Ref::Tmp(f.new_tmp(Some("o"), Cls::Kl));
            let addr = Ref::Tmp(f.new_tmp(Some("addr"), Cls::Kl));
            let ch = Ref::Tmp(f.new_tmp(Some("ch"), Cls::Kw));
            let ca = Ref::Con(f.new_con(Con::addr(
                Sym {
                    kind: SymKind::Glo,
                    id: sym_a,
                },
                0,
            )));
            f.blks[b].ins = vec![
                Ins::new(Op::Par, ValCls::Kl, o, Ref::None, Ref::None),
                Ins::new(Op::Add, ValCls::Kl, addr, ca, o),
                Ins::new(Op::Loadub, ValCls::Kw, ch, addr, Ref::None),
            ];
            f.blks[b].jmp = Jmp::new(JmpKind::Retw, ch);
            run_backend_pipeline(target, &mut f, &types, &mut ctx).unwrap()
        };

        assert_eq!(
            compile_sym_plus_reg(&Target::Amd64Sysv(Amd64Sysv)),
            concat!(
                ".text\n",
                ".globl f0\n",
                "f0:\n",
                "\tendbr64\n",
                "\tleaq a(%rip), %rax\n",
                "\tmovzbl (%rax, %rdi, 1), %eax\n",
                "\tret\n",
                ".type f0, @function\n",
                ".size f0, .-f0\n",
            )
        );
        assert_eq!(
            compile_sym_plus_reg(&Target::Amd64Apple(Amd64Apple)),
            concat!(
                ".text\n",
                ".globl _f0\n",
                "_f0:\n",
                "\tendbr64\n",
                "\tleaq _a(%rip), %rax\n",
                "\tmovzbl (%rax, %rdi, 1), %eax\n",
                "\tret\n",
            )
        );
        assert_eq!(
            compile_sym_plus_reg(&Target::Amd64Win(Amd64Win)),
            concat!(
                ".text\n",
                ".globl f0\n",
                "f0:\n",
                "\tendbr64\n",
                "\tleaq a(%rip), %rax\n",
                "\tmovzbl (%rax, %rcx, 1), %eax\n",
                "\tret\n",
            )
        );
    }
}
