//! AMD64 Windows x64 ABI lowering (`amd64/winabi.c`) with `D-C5` register-summary fixes.

use itertools::Itertools;
use qbe_ir::{
    Align, BlkId, Cls, CompileError, DebugCtx, DebugFlags, Fn, IndexVec, Ins, InsBuf, JmpKind,
    LoopInfo, MAX_ALLOC_BYTES, Op, Ref, TmpId, Typ, TypId, ValCls, print_fn,
};

use crate::amd64::reg::{AMD64_WINABI_RSAVE, R8, R9, RAX, RBP, RCX, RDX, XMM0, XMM1, XMM2, XMM3};

/// Mandatory caller-allocated home space for register parameters on Windows x64.
pub const SHADOW_SPACE_SIZE: u64 = 32;

#[derive(Copy, Clone, Eq, PartialEq, Debug, Default)]
enum ArgPassStyle {
    #[default]
    Invalid,
    Register,
    InlineOnStack,
    CopyAndPointerInRegister,
    CopyAndPointerOnStack,
    VarargsTag,
    EnvTag,
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
struct ArgClass {
    style: ArgPassStyle,
    align: Align,
    size: u64,
    cls: ValCls,
}

impl Default for ArgClass {
    fn default() -> Self {
        Self {
            style: ArgPassStyle::Invalid,
            align: Align::BYTE,
            size: 0,
            cls: ValCls::Kw,
        }
    }
}

#[derive(Copy, Clone, Eq, PartialEq, Debug, Default)]
struct RegisterUsage {
    num_regs_passed: usize,
    regs_passed: [[bool; 4]; 2],
    rax_returned: bool,
    xmm0_returned: bool,
    num_named_args_passed: usize,
    is_varargs_call: bool,
    has_env: bool,
}

impl RegisterUsage {
    fn to_call_arg_value(self) -> u32 {
        u32::from(self.rax_returned)
            | (u32::from(self.xmm0_returned) << 1)
            | (u32::from(self.regs_passed[0][0]) << 4)
            | (u32::from(self.regs_passed[0][1]) << 5)
            | (u32::from(self.regs_passed[0][2]) << 6)
            | (u32::from(self.regs_passed[0][3]) << 7)
            | (u32::from(self.regs_passed[1][0]) << 8)
            | (u32::from(self.regs_passed[1][1]) << 9)
            | (u32::from(self.regs_passed[1][2]) << 10)
            | (u32::from(self.regs_passed[1][3]) << 11)
            | (u32::from(self.has_env) << 12)
    }

    fn assign_register_or_stack(&mut self, arg: &mut ArgClass, is_float: bool, by_copy: bool) {
        if self.num_regs_passed == 4 {
            arg.style = if by_copy {
                ArgPassStyle::CopyAndPointerOnStack
            } else {
                ArgPassStyle::InlineOnStack
            };
        } else {
            self.regs_passed[usize::from(is_float)][self.num_regs_passed] = true;
            self.num_regs_passed += 1;
            arg.style = if by_copy {
                ArgPassStyle::CopyAndPointerInRegister
            } else {
                ArgPassStyle::Register
            };
        }
        self.num_named_args_passed += 1;
    }
}

#[inline]
fn align_up_checked(x: u64, al: u64, context: &str) -> Result<u64, CompileError> {
    if al <= 1 {
        return Ok(x);
    }
    x.checked_add(al - 1)
        .map(|v| v & !(al - 1))
        .ok_or_else(|| CompileError::InvalidInput {
            context: context.into(),
            message: format!("stack size {x} overflows alignment {al}"),
        })
}

fn blit_size(bytes: u64, context: &str) -> Result<i32, CompileError> {
    i32::try_from(bytes).map_err(|_| CompileError::InvalidInput {
        context: context.into(),
        message: format!("aggregate blit size {bytes} overflows 32-bit signed integer"),
    })
}

#[inline]
fn alloc_size_checked(bytes: u64, context: &str) -> Result<i64, CompileError> {
    if bytes >= MAX_ALLOC_BYTES {
        return Err(CompileError::InvalidInput {
            context: context.into(),
            message: format!("allocation size {bytes} overflows maximum stack allocation"),
        });
    }
    i64::try_from(bytes).map_err(|_| CompileError::InvalidInput {
        context: context.into(),
        message: format!("allocation size {bytes} overflows signed 64-bit integer"),
    })
}

#[inline]
fn stack_offset_i64(bytes: u64, context: &str) -> Result<i64, CompileError> {
    i64::try_from(bytes).map_err(|_| CompileError::InvalidInput {
        context: context.into(),
        message: format!("stack size {bytes} overflows signed 64-bit integer"),
    })
}

/// Returns whether a Windows x64 aggregate must be passed/returned via caller-allocated copy.
#[inline]
pub const fn type_is_by_copy(ty: &Typ) -> bool {
    ty.is_dark || !matches!(ty.size, 1 | 2 | 4 | 8)
}

/// Decodes return registers and `[int_count, fp_count]` from a Win64 `Ref::Call` summary.
pub fn amd64_winabi_retregs(call_ref: Ref) -> (u64, [u8; 2]) {
    let val = call_ref.as_call().unwrap_or(0);
    let num_int = (val & 1) as u8;
    // Shift right before masking so FP count is 0 or 1 rather than 0 or 2.
    let num_flt = ((val >> 1) & 1) as u8;
    let mut mask = 0u64;
    if num_int == 1 {
        mask |= 1u64 << RAX;
    }
    if num_flt == 1 {
        mask |= 1u64 << XMM0;
    }
    (mask, [num_int, num_flt])
}

/// Decodes argument registers and `[int_count, fp_count]` from a Win64 `Ref::Call` summary.
pub fn amd64_winabi_argregs(call_ref: Ref) -> (u64, [u8; 2]) {
    let val = call_ref.as_call().unwrap_or(0);
    let int_passed = (val >> 4) & 15;
    let float_passed = (val >> 8) & 15;
    let env_param = ((val >> 12) & 1) as u8;

    let mut mask = 0u64;
    if (int_passed & 1) != 0 {
        mask |= 1u64 << RCX;
    }
    if (int_passed & 2) != 0 {
        mask |= 1u64 << RDX;
    }
    if (int_passed & 4) != 0 {
        mask |= 1u64 << R8;
    }
    if (int_passed & 8) != 0 {
        mask |= 1u64 << R9;
    }
    if (float_passed & 1) != 0 {
        mask |= 1u64 << XMM0;
    }
    if (float_passed & 2) != 0 {
        mask |= 1u64 << XMM1;
    }
    if (float_passed & 4) != 0 {
        mask |= 1u64 << XMM2;
    }
    if (float_passed & 8) != 0 {
        mask |= 1u64 << XMM3;
    }
    if env_param != 0 {
        mask |= 1u64 << RAX;
    }

    let p0 = (int_passed.count_ones() as u8) + env_param;
    let p1 = float_passed.count_ones() as u8;
    (mask, [p0, p1])
}

fn register_for_arg(cls: ValCls, counter: usize) -> Ref {
    if cls.kbase() == 0 {
        Ref::Tmp(TmpId(u32::from(AMD64_WINABI_RSAVE[counter])))
    } else {
        Ref::Tmp(TmpId(u32::from(XMM0 + (counter as u8))))
    }
}

fn classify_arguments(
    reg_usage: &mut RegisterUsage,
    ins: &[Ins],
    types: &IndexVec<TypId, Typ>,
) -> Result<(Vec<ArgClass>, Ref), CompileError> {
    let mut env = Ref::None;
    let classes: Vec<ArgClass> = ins
        .iter()
        .map(|instr| {
            let mut arg = ArgClass::default();
            match instr.op {
                Op::Arg | Op::Par => {
                    reg_usage.assign_register_or_stack(&mut arg, instr.cls.kbase() != 0, false);
                    arg.cls = instr.cls;
                    arg.align = Align::ALIGN8;
                    arg.size = 8;
                }
                Op::Argc | Op::Parc => {
                    let tid = instr.arg[0]
                        .as_type()
                        .ok_or_else(|| CompileError::Internal {
                            pass: "amd64_win",
                            message: "parc/argc missing type operand".into(),
                        })?;
                    let ty = &types[tid];
                    let by_copy = type_is_by_copy(ty);
                    reg_usage.assign_register_or_stack(&mut arg, false, by_copy);
                    arg.cls = if !by_copy && ty.size <= 4 {
                        ValCls::Kw
                    } else {
                        ValCls::Kl
                    };
                    arg.align = Align::ALIGN8;
                    arg.size = ty.size;
                }
                Op::Arge => {
                    env = instr.arg[0];
                    arg.style = ArgPassStyle::EnvTag;
                    reg_usage.has_env = true;
                }
                Op::Pare => {
                    env = instr.to;
                    arg.style = ArgPassStyle::EnvTag;
                    reg_usage.has_env = true;
                }
                Op::Argv => {
                    reg_usage.is_varargs_call = true;
                    arg.style = ArgPassStyle::VarargsTag;
                }
                other => {
                    return Err(CompileError::Internal {
                        pass: "amd64_win",
                        message: format!("unexpected op {other:?} in amd64_win classify_arguments"),
                    });
                }
            }
            Ok(arg)
        })
        .try_collect()?;

    if reg_usage.has_env && reg_usage.is_varargs_call {
        return Err(CompileError::InvalidInput {
            context: "amd64_win".into(),
            message: "can't use env with varargs".into(),
        });
    }

    if reg_usage.is_varargs_call {
        (0..4).for_each(|i| {
            if reg_usage.regs_passed[1][i] {
                reg_usage.regs_passed[0][i] = true;
            }
        });
    }

    Ok((classes, env))
}

fn lower_call(
    fn_: &mut Fn,
    types: &IndexVec<TypId, Typ>,
    args: &[Ins],
    call_ins: Ins,
    buf: &mut InsBuf,
    extra_allocs: &mut Vec<Ins>,
) -> Result<(), CompileError> {
    let mut reg_usage = RegisterUsage::default();
    let mut ret_arg_class = ArgClass::default();

    let il_has_struct_return = !call_ins.arg[1].is_none();
    let is_struct_return = if let Some(retty) = call_ins.arg[1].as_type() {
        let ret_type = &types[retty];
        let by_copy = type_is_by_copy(ret_type);
        if by_copy {
            reg_usage.assign_register_or_stack(&mut ret_arg_class, false, true);
        }
        ret_arg_class.size = ret_type.size;
        by_copy
    } else {
        false
    };

    let (arg_classes, env) = classify_arguments(&mut reg_usage, args, types)?;

    let raw_stack_usage =
        arg_classes
            .iter()
            .try_fold(0u64, |acc, arg| -> Result<u64, CompileError> {
                match arg.style {
                    ArgPassStyle::InlineOnStack => {
                        if arg.align > Align::ALIGN16 {
                            return Err(CompileError::InvalidInput {
                                context: "amd64_win".into(),
                                message: "win abi cannot pass alignments > 16".into(),
                            });
                        }
                        acc.checked_add(arg.size)
                            .ok_or_else(|| CompileError::InvalidInput {
                                context: "amd64_win".into(),
                                message: "call stack argument size overflow".into(),
                            })
                    }
                    ArgPassStyle::CopyAndPointerOnStack => {
                        acc.checked_add(8)
                            .ok_or_else(|| CompileError::InvalidInput {
                                context: "amd64_win".into(),
                                message: "call stack argument size overflow".into(),
                            })
                    }
                    _ => Ok(acc),
                }
            })?;
    let stack_usage = align_up_checked(raw_stack_usage, 16, "amd64_win")?;
    let total_stack =
        stack_usage
            .checked_add(SHADOW_SPACE_SIZE)
            .ok_or_else(|| CompileError::InvalidInput {
                context: "amd64_win".into(),
                message: "call stack frame size overflow".into(),
            })?;
    let total_stack_i64 = stack_offset_i64(total_stack, "amd64_win")?;
    let neg_stack_i64 =
        total_stack_i64
            .checked_neg()
            .ok_or_else(|| CompileError::InvalidInput {
                context: "amd64_win".into(),
                message: format!("call stack frame size {total_stack} overflows negated offset"),
            })?;

    let stack_size_ref = Ref::Con(fn_.get_con(neg_stack_i64));
    buf.emit(Ins::new(
        Op::Salloc,
        ValCls::Kl,
        Ref::None,
        stack_size_ref,
        Ref::None,
    ));

    let return_pad_ref = if is_struct_return {
        let ret_pad_ref = Ref::Tmp(fn_.new_tmp(Some("abi.ret_pad"), Cls::Kl));
        let ret_sz = alloc_size_checked(ret_arg_class.size, "amd64_win")?;
        let sz_con = Ref::Con(fn_.get_con(ret_sz));
        extra_allocs.push(Ins::new(
            Op::Alloc8,
            ValCls::Kl,
            ret_pad_ref,
            sz_con,
            Ref::None,
        ));
        reg_usage.rax_returned = true;
        buf.emit(Ins::new(
            Op::Copy,
            call_ins.cls,
            call_ins.to,
            Ref::Tmp(TmpId(u32::from(RAX))),
            Ref::None,
        ));
        Some(ret_pad_ref)
    } else if il_has_struct_return {
        let c8 = Ref::Con(fn_.get_con(8));
        extra_allocs.push(Ins::new(Op::Alloc8, ValCls::Kl, call_ins.to, c8, Ref::None));
        let copy = Ref::Tmp(fn_.new_tmp(Some("abi.copy"), Cls::Kl));
        buf.emit(Ins::new(
            Op::Storel,
            ValCls::Kw,
            Ref::None,
            copy,
            call_ins.to,
        ));
        buf.emit(Ins::new(
            Op::Copy,
            ValCls::Kl,
            copy,
            Ref::Tmp(TmpId(u32::from(RAX))),
            Ref::None,
        ));
        reg_usage.rax_returned = true;
        None
    } else if call_ins.cls.kbase() == 0 {
        buf.emit(Ins::new(
            Op::Copy,
            call_ins.cls,
            call_ins.to,
            Ref::Tmp(TmpId(u32::from(RAX))),
            Ref::None,
        ));
        reg_usage.rax_returned = true;
        None
    } else {
        buf.emit(Ins::new(
            Op::Copy,
            call_ins.cls,
            call_ins.to,
            Ref::Tmp(TmpId(u32::from(XMM0))),
            Ref::None,
        ));
        reg_usage.xmm0_returned = true;
        None
    };

    buf.emit(Ins::new(
        Op::Call,
        call_ins.cls,
        Ref::None,
        call_ins.arg[0],
        Ref::Call(reg_usage.to_call_arg_value()),
    ));

    if env != Ref::None {
        buf.emit(Ins::new(
            Op::Copy,
            ValCls::Kl,
            Ref::Tmp(TmpId(u32::from(RAX))),
            env,
            Ref::None,
        ));
    }

    if reg_usage.is_varargs_call {
        [
            (0usize, XMM0, RCX),
            (1, XMM1, RDX),
            (2, XMM2, R8),
            (3, XMM3, R9),
        ]
        .into_iter()
        .for_each(|(idx, flt_reg, int_reg)| {
            if reg_usage.regs_passed[1][idx] {
                buf.emit(Ins::new(
                    Op::Cast,
                    ValCls::Kl,
                    Ref::Tmp(TmpId(u32::from(int_reg))),
                    Ref::Tmp(TmpId(u32::from(flt_reg))),
                    Ref::None,
                ));
            }
        });
    }

    let mut reg_counter = 0usize;
    if let Some(ret_pad) = return_pad_ref {
        let first_reg = register_for_arg(ValCls::Kl, reg_counter);
        reg_counter += 1;
        buf.emit(Ins::new(
            Op::Copy,
            ValCls::Kl,
            first_reg,
            ret_pad,
            Ref::None,
        ));
    }

    let arg_stack_slots = Ref::Tmp(fn_.new_tmp(Some("abi.args"), Cls::Kl));
    let mut slot_offset = SHADOW_SPACE_SIZE;
    args.iter()
        .zip_eq(&arg_classes)
        .try_for_each(|(instr, arg)| -> Result<(), CompileError> {
            match arg.style {
                ArgPassStyle::Register => {
                    let into = register_for_arg(arg.cls, reg_counter);
                    reg_counter += 1;
                    if instr.op == Op::Argc {
                        buf.emit(Ins::new(Op::Load, arg.cls, into, instr.arg[1], Ref::None));
                    } else {
                        buf.emit(Ins::new(Op::Copy, instr.cls, into, instr.arg[0], Ref::None));
                    }
                }
                ArgPassStyle::InlineOnStack => {
                    let slot = Ref::Tmp(fn_.new_tmp(Some("abi.off"), Cls::Kl));
                    if instr.op == Op::Argc {
                        let smalltmp =
                            Ref::Tmp(fn_.new_tmp(Some("abi.smalltmp"), arg.cls.as_cls()));
                        buf.emit(Ins::new(Op::Storel, ValCls::Kw, Ref::None, smalltmp, slot));
                        buf.emit(Ins::new(
                            Op::Load,
                            arg.cls,
                            smalltmp,
                            instr.arg[1],
                            Ref::None,
                        ));
                    } else {
                        buf.emit(Ins::new(
                            Op::Storel,
                            ValCls::Kw,
                            Ref::None,
                            instr.arg[0],
                            slot,
                        ));
                    }
                    let coff_i64 = stack_offset_i64(slot_offset, "amd64_win")?;
                    let coff = Ref::Con(fn_.get_con(coff_i64));
                    buf.emit(Ins::new(Op::Add, ValCls::Kl, slot, arg_stack_slots, coff));
                    slot_offset = slot_offset.checked_add(arg.size).ok_or_else(|| {
                        CompileError::InvalidInput {
                            context: "amd64_win".into(),
                            message: "stack argument offset overflow".into(),
                        }
                    })?;
                }
                ArgPassStyle::CopyAndPointerInRegister | ArgPassStyle::CopyAndPointerOnStack => {
                    let copy_sz = alloc_size_checked(arg.size, "amd64_win")?;
                    let bsz = blit_size(arg.size, &fn_.name)?;
                    let copy_ref = Ref::Tmp(fn_.new_tmp(Some("abi.copy"), Cls::Kl));
                    let sz_con = Ref::Con(fn_.get_con(copy_sz));
                    extra_allocs.push(Ins::new(
                        Op::Alloc8,
                        ValCls::Kl,
                        copy_ref,
                        sz_con,
                        Ref::None,
                    ));
                    buf.emit(Ins::new(
                        Op::Blit1,
                        ValCls::Kw,
                        Ref::None,
                        Ref::Int(bsz),
                        Ref::None,
                    ));
                    buf.emit(Ins::new(
                        Op::Blit0,
                        ValCls::Kw,
                        Ref::None,
                        instr.arg[1],
                        copy_ref,
                    ));
                    if arg.style == ArgPassStyle::CopyAndPointerInRegister {
                        let into = register_for_arg(arg.cls, reg_counter);
                        reg_counter += 1;
                        buf.emit(Ins::new(Op::Copy, ValCls::Kl, into, copy_ref, Ref::None));
                    } else {
                        let slot = Ref::Tmp(fn_.new_tmp(Some("abi.off"), Cls::Kl));
                        buf.emit(Ins::new(Op::Storel, ValCls::Kw, Ref::None, copy_ref, slot));
                        let coff_i64 = stack_offset_i64(slot_offset, "amd64_win")?;
                        let coff = Ref::Con(fn_.get_con(coff_i64));
                        buf.emit(Ins::new(Op::Add, ValCls::Kl, slot, arg_stack_slots, coff));
                        slot_offset = slot_offset.checked_add(8).ok_or_else(|| {
                            CompileError::InvalidInput {
                                context: "amd64_win".into(),
                                message: "stack argument offset overflow".into(),
                            }
                        })?;
                    }
                }
                ArgPassStyle::EnvTag | ArgPassStyle::VarargsTag => {}
                ArgPassStyle::Invalid => {
                    return Err(CompileError::Internal {
                        pass: "amd64_win",
                        message: "invalid argument pass style in lower_call".into(),
                    });
                }
            }
            Ok(())
        })?;

    if stack_usage != 0 {
        let total = Ref::Con(fn_.get_con(total_stack_i64));
        buf.emit(Ins::new(
            Op::Salloc,
            ValCls::Kl,
            arg_stack_slots,
            total,
            Ref::None,
        ));
    } else {
        let shadow = Ref::Con(fn_.get_con(SHADOW_SPACE_SIZE as i64));
        buf.emit(Ins::new(
            Op::Salloc,
            ValCls::Kl,
            Ref::None,
            shadow,
            Ref::None,
        ));
    }

    Ok(())
}

fn lower_block_return(
    bid: BlkId,
    fn_: &mut Fn,
    types: &IndexVec<TypId, Typ>,
    buf: &mut InsBuf,
) -> Result<(), CompileError> {
    let jmp = fn_.blks[bid].jmp;
    if !jmp.kind.is_ret() || jmp.kind == JmpKind::Ret0 {
        return Ok(());
    }

    let ret_arg = jmp.arg;
    fn_.blks[bid].jmp.kind = JmpKind::Ret0;
    let mut reg_usage = RegisterUsage::default();

    if jmp.kind == JmpKind::Retc {
        let retty = fn_.retty.ok_or_else(|| CompileError::Internal {
            pass: "amd64_win",
            message: "retc in function without return type".into(),
        })?;
        let ty = &types[retty];
        if type_is_by_copy(ty) {
            if fn_.retr.as_tmp().is_none() {
                return Err(CompileError::Internal {
                    pass: "amd64_win",
                    message: "missing indirect return pointer temporary".into(),
                });
            }
            let bsz = blit_size(ty.size, &fn_.name)?;
            buf.emit(Ins::new(
                Op::Copy,
                ValCls::Kl,
                Ref::Tmp(TmpId(u32::from(RAX))),
                fn_.retr,
                Ref::None,
            ));
            buf.emit(Ins::new(
                Op::Blit1,
                ValCls::Kw,
                Ref::None,
                Ref::Int(bsz),
                Ref::None,
            ));
            buf.emit(Ins::new(
                Op::Blit0,
                ValCls::Kw,
                Ref::None,
                ret_arg,
                fn_.retr,
            ));
        } else {
            buf.emit(Ins::new(
                Op::Load,
                ValCls::Kl,
                Ref::Tmp(TmpId(u32::from(RAX))),
                ret_arg,
                Ref::None,
            ));
        }
        reg_usage.rax_returned = true;
    } else {
        let k = match jmp.kind {
            JmpKind::Retw => ValCls::Kw,
            JmpKind::Retl => ValCls::Kl,
            JmpKind::Rets => ValCls::Ks,
            JmpKind::Retd => ValCls::Kd,
            other => {
                return Err(CompileError::Internal {
                    pass: "amd64_win",
                    message: format!("unexpected return kind {other:?} in amd64_win"),
                });
            }
        };
        if k.kbase() == 0 {
            buf.emit(Ins::new(
                Op::Copy,
                k,
                Ref::Tmp(TmpId(u32::from(RAX))),
                ret_arg,
                Ref::None,
            ));
            reg_usage.rax_returned = true;
        } else {
            buf.emit(Ins::new(
                Op::Copy,
                k,
                Ref::Tmp(TmpId(u32::from(XMM0))),
                ret_arg,
                Ref::None,
            ));
            reg_usage.xmm0_returned = true;
        }
    }

    fn_.blks[bid].jmp.arg = Ref::Call(reg_usage.to_call_arg_value());
    Ok(())
}

fn lower_vastart(
    fn_: &mut Fn,
    param_reg_usage: RegisterUsage,
    valist: Ref,
    buf: &mut InsBuf,
) -> Result<(), CompileError> {
    if !fn_.vararg {
        return Err(CompileError::InvalidInput {
            context: "amd64_win".into(),
            message: "vastart in non-variadic function".into(),
        });
    }
    let offset = Ref::Tmp(fn_.new_tmp(Some("abi.vastart"), Cls::Kl));
    buf.emit(Ins::new(Op::Storel, ValCls::Kw, Ref::None, offset, valist));
    let va_off = i64::try_from(param_reg_usage.num_named_args_passed)
        .ok()
        .and_then(|n| n.checked_mul(8))
        .and_then(|n| n.checked_add(16))
        .ok_or_else(|| CompileError::InvalidInput {
            context: "amd64_win".into(),
            message: "variadic argument offset overflow".into(),
        })?;
    let c = Ref::Con(fn_.get_con(va_off));
    buf.emit(Ins::new(
        Op::Add,
        ValCls::Kl,
        offset,
        Ref::Tmp(TmpId(u32::from(RBP))),
        c,
    ));
    Ok(())
}

fn lower_vaarg(fn_: &mut Fn, vaarg_instr: Ins, buf: &mut InsBuf) {
    let inc = Ref::Tmp(fn_.new_tmp(Some("abi.vaarg.inc"), Cls::Kl));
    let ptr = Ref::Tmp(fn_.new_tmp(Some("abi.vaarg.ptr"), Cls::Kl));
    let c8 = Ref::Con(fn_.get_con(8));
    buf.emit(Ins::new(
        Op::Storel,
        ValCls::Kw,
        Ref::None,
        inc,
        vaarg_instr.arg[0],
    ));
    buf.emit(Ins::new(Op::Add, ValCls::Kl, inc, ptr, c8));
    buf.emit(Ins::new(
        Op::Load,
        vaarg_instr.cls,
        vaarg_instr.to,
        ptr,
        Ref::None,
    ));
    buf.emit(Ins::new(
        Op::Load,
        ValCls::Kl,
        ptr,
        vaarg_instr.arg[0],
        Ref::None,
    ));
}

fn lower_func_parameters(
    fn_: &mut Fn,
    types: &IndexVec<TypId, Typ>,
) -> Result<RegisterUsage, CompileError> {
    let start = fn_.start;
    let par_end = fn_.blks[start]
        .ins
        .iter()
        .position(|i| !i.op.is_par())
        .unwrap_or(fn_.blks[start].ins.len());
    let pars = fn_.blks[start].ins[..par_end].to_vec();

    let mut buf = InsBuf::with_capacity(pars.len() * 2 + 4);
    let mut reg_counter = 0usize;
    let mut reg_usage = RegisterUsage::default();

    if let Some(retty) = fn_.retty
        && type_is_by_copy(&types[retty])
    {
        let mut arg_ret = ArgClass::default();
        reg_usage.assign_register_or_stack(&mut arg_ret, false, true);
        let ret_ref = Ref::Tmp(fn_.new_tmp(Some("abi.ret"), Cls::Kl));
        buf.emit(Ins::new(
            Op::Copy,
            ValCls::Kl,
            ret_ref,
            Ref::Tmp(TmpId(u32::from(RCX))),
            Ref::None,
        ));
        fn_.retr = ret_ref;
        reg_counter += 1;
    }

    let (arg_classes, env) = classify_arguments(&mut reg_usage, &pars, types)?;
    if fn_.vararg && reg_usage.has_env {
        return Err(CompileError::InvalidInput {
            context: "amd64_win".into(),
            message: "can't use env with varargs".into(),
        });
    }

    fn_.reg = amd64_winabi_argregs(Ref::Call(reg_usage.to_call_arg_value())).0;

    let mut slot_offset = ((SHADOW_SPACE_SIZE as i32) / 4) + 4;
    pars.iter()
        .zip_eq(&arg_classes)
        .try_for_each(|(instr, arg)| -> Result<(), CompileError> {
            match arg.style {
                ArgPassStyle::Register => {
                    let from = register_for_arg(arg.cls, reg_counter);
                    reg_counter += 1;
                    if instr.op == Op::Parc {
                        let tmp = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
                        let par_sz = alloc_size_checked(arg.size, "amd64_win")?;
                        let sz_con = Ref::Con(fn_.get_con(par_sz));
                        buf.emit(Ins::new(Op::Storel, ValCls::Kw, Ref::None, tmp, instr.to));
                        buf.emit(Ins::new(Op::Copy, instr.cls, tmp, from, Ref::None));
                        buf.emit(Ins::new(
                            Op::Alloc8,
                            ValCls::Kl,
                            instr.to,
                            sz_con,
                            Ref::None,
                        ));
                    } else {
                        buf.emit(Ins::new(Op::Copy, instr.cls, instr.to, from, Ref::None));
                    }
                }
                ArgPassStyle::InlineOnStack => {
                    if instr.op == Op::Parc {
                        let tmp = Ref::Tmp(fn_.new_tmp(Some("abi"), Cls::Kl));
                        let par_sz = alloc_size_checked(arg.size, "amd64_win")?;
                        let sz_con = Ref::Con(fn_.get_con(par_sz));
                        buf.emit(Ins::new(Op::Storel, ValCls::Kw, Ref::None, tmp, instr.to));
                        buf.emit(Ins::new(
                            Op::Copy,
                            instr.cls,
                            tmp,
                            Ref::Slot(-slot_offset),
                            Ref::None,
                        ));
                        buf.emit(Ins::new(
                            Op::Alloc8,
                            ValCls::Kl,
                            instr.to,
                            sz_con,
                            Ref::None,
                        ));
                    } else {
                        buf.emit(Ins::new(
                            Op::Copy,
                            ValCls::Kl,
                            instr.to,
                            Ref::Slot(-slot_offset),
                            Ref::None,
                        ));
                    }
                    slot_offset =
                        slot_offset
                            .checked_add(2)
                            .ok_or_else(|| CompileError::InvalidInput {
                                context: "amd64_win".into(),
                                message: "parameter stack offset overflow".into(),
                            })?;
                }
                ArgPassStyle::CopyAndPointerOnStack => {
                    buf.emit(Ins::new(
                        Op::Load,
                        ValCls::Kl,
                        instr.to,
                        Ref::Slot(-slot_offset),
                        Ref::None,
                    ));
                    slot_offset =
                        slot_offset
                            .checked_add(2)
                            .ok_or_else(|| CompileError::InvalidInput {
                                context: "amd64_win".into(),
                                message: "parameter stack offset overflow".into(),
                            })?;
                }
                ArgPassStyle::CopyAndPointerInRegister => {
                    let from = register_for_arg(ValCls::Kl, reg_counter);
                    reg_counter += 1;
                    buf.emit(Ins::new(Op::Copy, ValCls::Kl, instr.to, from, Ref::None));
                }
                ArgPassStyle::EnvTag => {}
                ArgPassStyle::VarargsTag | ArgPassStyle::Invalid => {
                    return Err(CompileError::Internal {
                        pass: "amd64_win",
                        message: "unexpected argument pass style in lower_func_parameters".into(),
                    });
                }
            }
            Ok(())
        })?;

    if env != Ref::None {
        buf.emit(Ins::new(
            Op::Copy,
            ValCls::Kl,
            env,
            Ref::Tmp(TmpId(u32::from(RAX))),
            Ref::None,
        ));
    }

    let rest = fn_.blks[start].ins.split_off(par_end);
    fn_.blks[start].ins = buf.finish();
    fn_.blks[start].ins.extend(rest);

    Ok(reg_usage)
}

/// Lowers AMD64 Windows x64 parameters, calls, returns, and variadics (`amd64/winabi.c:amd64_winabi_abi`).
pub fn abi1(
    fn_: &mut Fn,
    types: &IndexVec<TypId, Typ>,
    _loop_info: Option<&mut LoopInfo>,
    dbg: Option<&mut DebugCtx<'_>>,
) -> Result<(), CompileError> {
    if fn_.blks.is_empty() {
        return Ok(());
    }

    let param_reg_usage = lower_func_parameters(fn_, types)?;
    let start = fn_.start;

    let blocks: Vec<BlkId> = if fn_.rpo.is_empty() {
        fn_.blks.indices().collect()
    } else {
        fn_.rpo.clone()
    };
    let ordered: Vec<BlkId> = blocks
        .into_iter()
        .filter(|&bid| bid != start)
        .chain(std::iter::once(start))
        .collect();

    let mut extra_allocs = Vec::new();
    ordered
        .into_iter()
        .try_for_each(|bid| -> Result<(), CompileError> {
            let mut buf = InsBuf::with_capacity(fn_.blks[bid].ins.len() + 8);
            lower_block_return(bid, fn_, types, &mut buf)?;
            let old_ins = std::mem::take(&mut fn_.blks[bid].ins);
            let mut idx = old_ins.len();

            std::iter::from_fn(|| {
                if idx == 0 {
                    return None;
                }
                idx -= 1;
                let ins = old_ins[idx];
                let res = match ins.op {
                    Op::Call => {
                        let arg_start = old_ins[..idx]
                            .iter()
                            .rposition(|x| !x.op.is_arg())
                            .map_or(0, |p| p + 1);
                        let r = lower_call(
                            fn_,
                            types,
                            &old_ins[arg_start..idx],
                            ins,
                            &mut buf,
                            &mut extra_allocs,
                        );
                        idx = arg_start;
                        r
                    }
                    Op::Vastart => lower_vastart(fn_, param_reg_usage, ins.arg[0], &mut buf),
                    Op::Vaarg => {
                        lower_vaarg(fn_, ins, &mut buf);
                        Ok(())
                    }
                    op if op.is_arg() => Err(CompileError::Internal {
                        pass: "amd64_win",
                        message: format!("stray {op:?} without call"),
                    }),
                    _ => {
                        buf.emit(ins);
                        Ok(())
                    }
                };
                Some(res)
            })
            .try_for_each(|r| r)?;

            if bid == start {
                extra_allocs
                    .iter()
                    .rev()
                    .copied()
                    .for_each(|ins| buf.emit(ins));
            }
            fn_.blks[bid].ins = buf.finish();
            Ok(())
        })?;

    if let Some(ctx) = dbg
        && ctx.is_enabled(DebugFlags::A)
    {
        writeln!(ctx.out, "\n> After ABI lowering:")?;
        print_fn(fn_, ctx.interner, ctx.out)?;
    }

    Ok(())
}
