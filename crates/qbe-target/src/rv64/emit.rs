//! RV64 ELF GAS emission (`rv64/emit.c`).

use std::io::Write;

use qbe_ir::{
    BlkId, CfgInfo, CompileError, Con, EmitContext, Fn, Ins, JmpKind, Op, Ref, Sym, SymKind, TmpId,
    ValCls,
};

use crate::rv64::reg::{
    A0, A1, A2, A3, A4, A5, A6, A7, FA0, FA1, FA2, FA3, FA4, FA5, FA6, FA7, FP, FS0, FS1, FS2, FS3,
    FS4, FS5, FS6, FS7, FS8, FS9, FS10, FS11, FT0, FT1, FT2, FT3, FT4, FT5, FT6, FT7, FT8, FT9,
    FT10, FT11, GP, RA, RV64_RCLOB, S1, S2, S3, S4, S5, S6, S7, S8, S9, S10, S11, SP, T0, T1, T2,
    T3, T4, T5, T6, TP,
};

struct EmitState<'a> {
    out: &'a mut dyn Write,
    fn_: &'a Fn,
    emit_ctx: &'a EmitContext,
}

fn rname(reg: u32) -> Result<&'static str, CompileError> {
    let Ok(r) = u8::try_from(reg) else {
        return Err(CompileError::Internal {
            pass: "rv64_emit",
            message: format!("invalid RV64 register id {reg}"),
        });
    };
    match r {
        FP => Ok("fp"),
        SP => Ok("sp"),
        GP => Ok("gp"),
        TP => Ok("tp"),
        RA => Ok("ra"),
        T0 => Ok("t0"),
        T1 => Ok("t1"),
        T2 => Ok("t2"),
        T3 => Ok("t3"),
        T4 => Ok("t4"),
        T5 => Ok("t5"),
        A0 => Ok("a0"),
        A1 => Ok("a1"),
        A2 => Ok("a2"),
        A3 => Ok("a3"),
        A4 => Ok("a4"),
        A5 => Ok("a5"),
        A6 => Ok("a6"),
        A7 => Ok("a7"),
        S1 => Ok("s1"),
        S2 => Ok("s2"),
        S3 => Ok("s3"),
        S4 => Ok("s4"),
        S5 => Ok("s5"),
        S6 => Ok("s6"),
        S7 => Ok("s7"),
        S8 => Ok("s8"),
        S9 => Ok("s9"),
        S10 => Ok("s10"),
        S11 => Ok("s11"),
        FT0 => Ok("ft0"),
        FT1 => Ok("ft1"),
        FT2 => Ok("ft2"),
        FT3 => Ok("ft3"),
        FT4 => Ok("ft4"),
        FT5 => Ok("ft5"),
        FT6 => Ok("ft6"),
        FT7 => Ok("ft7"),
        FT8 => Ok("ft8"),
        FT9 => Ok("ft9"),
        FT10 => Ok("ft10"),
        FA0 => Ok("fa0"),
        FA1 => Ok("fa1"),
        FA2 => Ok("fa2"),
        FA3 => Ok("fa3"),
        FA4 => Ok("fa4"),
        FA5 => Ok("fa5"),
        FA6 => Ok("fa6"),
        FA7 => Ok("fa7"),
        FS0 => Ok("fs0"),
        FS1 => Ok("fs1"),
        FS2 => Ok("fs2"),
        FS3 => Ok("fs3"),
        FS4 => Ok("fs4"),
        FS5 => Ok("fs5"),
        FS6 => Ok("fs6"),
        FS7 => Ok("fs7"),
        FS8 => Ok("fs8"),
        FS9 => Ok("fs9"),
        FS10 => Ok("fs10"),
        FS11 => Ok("fs11"),
        T6 => Ok("t6"),
        FT11 => Ok("ft11"),
        _ => Err(CompileError::Internal {
            pass: "rv64_emit",
            message: format!("unknown RV64 register id {r}"),
        }),
    }
}

fn lookup_omap(op: Op, cls: ValCls) -> Option<&'static str> {
    let is_int = cls.kbase() == 0;
    match op {
        Op::Add => Some(if is_int {
            "add%k %=, %0, %1"
        } else {
            "fadd.%k %=, %0, %1"
        }),
        Op::Sub => Some(if is_int {
            "sub%k %=, %0, %1"
        } else {
            "fsub.%k %=, %0, %1"
        }),
        Op::Neg => Some(if is_int {
            "neg%k %=, %0"
        } else {
            "fneg.%k %=, %0"
        }),
        Op::Div => Some(if is_int {
            "div%k %=, %0, %1"
        } else {
            "fdiv.%k %=, %0, %1"
        }),
        Op::Rem if is_int => Some("rem%k %=, %0, %1"),
        Op::Udiv if is_int => Some("divu%k %=, %0, %1"),
        Op::Urem if is_int => Some("remu%k %=, %0, %1"),
        Op::Mul => Some(if is_int {
            "mul%k %=, %0, %1"
        } else {
            "fmul.%k %=, %0, %1"
        }),
        Op::And if is_int => Some("and %=, %0, %1"),
        Op::Or if is_int => Some("or %=, %0, %1"),
        Op::Xor if is_int => Some("xor %=, %0, %1"),
        Op::Sar if is_int => Some("sra%k %=, %0, %1"),
        Op::Shr if is_int => Some("srl%k %=, %0, %1"),
        Op::Shl if is_int => Some("sll%k %=, %0, %1"),
        Op::Csltl if is_int => Some("slt %=, %0, %1"),
        Op::Cultl if is_int => Some("sltu %=, %0, %1"),
        Op::Ceqs if is_int => Some("feq.s %=, %0, %1"),
        Op::Cges if is_int => Some("fge.s %=, %0, %1"),
        Op::Cgts if is_int => Some("fgt.s %=, %0, %1"),
        Op::Cles if is_int => Some("fle.s %=, %0, %1"),
        Op::Clts if is_int => Some("flt.s %=, %0, %1"),
        Op::Ceqd if is_int => Some("feq.d %=, %0, %1"),
        Op::Cged if is_int => Some("fge.d %=, %0, %1"),
        Op::Cgtd if is_int => Some("fgt.d %=, %0, %1"),
        Op::Cled if is_int => Some("fle.d %=, %0, %1"),
        Op::Cltd if is_int => Some("flt.d %=, %0, %1"),
        Op::Storeb if cls == ValCls::Kw => Some("sb %0, %M1"),
        Op::Storeh if cls == ValCls::Kw => Some("sh %0, %M1"),
        Op::Storew if cls == ValCls::Kw => Some("sw %0, %M1"),
        Op::Storel if is_int => Some("sd %0, %M1"),
        Op::Stores if cls == ValCls::Kw => Some("fsw %0, %M1"),
        Op::Stored if cls == ValCls::Kw => Some("fsd %0, %M1"),
        Op::Loadsb if is_int => Some("lb %=, %M0"),
        Op::Loadub if is_int => Some("lbu %=, %M0"),
        Op::Loadsh if is_int => Some("lh %=, %M0"),
        Op::Loaduh if is_int => Some("lhu %=, %M0"),
        Op::Loadsw if is_int => Some("lw %=, %M0"),
        Op::Loaduw => match cls {
            ValCls::Kw => Some("lw %=, %M0"),
            ValCls::Kl => Some("lwu %=, %M0"),
            _ => None,
        },
        Op::Load => Some(match cls {
            ValCls::Kw => "lw %=, %M0",
            ValCls::Kl => "ld %=, %M0",
            ValCls::Ks => "flw %=, %M0",
            ValCls::Kd => "fld %=, %M0",
        }),
        Op::Extsb if is_int => Some("sext.b %=, %0"),
        Op::Extub if is_int => Some("zext.b %=, %0"),
        Op::Extsh if is_int => Some("sext.h %=, %0"),
        Op::Extuh if is_int => Some("zext.h %=, %0"),
        Op::Extsw if cls == ValCls::Kl => Some("sext.w %=, %0"),
        Op::Extuw if cls == ValCls::Kl => Some("zext.w %=, %0"),
        Op::Truncd if cls == ValCls::Ks => Some("fcvt.s.d %=, %0"),
        Op::Exts if cls == ValCls::Kd => Some("fcvt.d.s %=, %0"),
        Op::Stosi => match cls {
            ValCls::Kw => Some("fcvt.w.s %=, %0, rtz"),
            ValCls::Kl => Some("fcvt.l.s %=, %0, rtz"),
            _ => None,
        },
        Op::Stoui => match cls {
            ValCls::Kw => Some("fcvt.wu.s %=, %0, rtz"),
            ValCls::Kl => Some("fcvt.lu.s %=, %0, rtz"),
            _ => None,
        },
        Op::Dtosi => match cls {
            ValCls::Kw => Some("fcvt.w.d %=, %0, rtz"),
            ValCls::Kl => Some("fcvt.l.d %=, %0, rtz"),
            _ => None,
        },
        Op::Dtoui => match cls {
            ValCls::Kw => Some("fcvt.wu.d %=, %0, rtz"),
            ValCls::Kl => Some("fcvt.lu.d %=, %0, rtz"),
            _ => None,
        },
        Op::Swtof => Some("fcvt.%k.w %=, %0"),
        Op::Uwtof => Some("fcvt.%k.wu %=, %0"),
        Op::Sltof => Some("fcvt.%k.l %=, %0"),
        Op::Ultof => Some("fcvt.%k.lu %=, %0"),
        Op::Cast => Some(match cls {
            ValCls::Kw => "fmv.x.w %=, %0",
            ValCls::Kl => "fmv.x.d %=, %0",
            ValCls::Ks => "fmv.w.x %=, %0",
            ValCls::Kd => "fmv.d.x %=, %0",
        }),
        Op::Copy => Some(if is_int { "mv %=, %0" } else { "fmv.%k %=, %0" }),
        Op::Swap => Some(if is_int {
            "mv %?, %0\n\tmv %0, %1\n\tmv %1, %?"
        } else {
            "fmv.%k %?, %0\n\tfmv.%k %0, %1\n\tfmv.%k %1, %?"
        }),
        Op::Reqz if is_int => Some("seqz %=, %0"),
        Op::Rnez if is_int => Some("snez %=, %0"),
        Op::Call if cls == ValCls::Kw => Some("jalr %0"),
        _ => None,
    }
}

fn slot_offset(r: Ref, fn_: &Fn) -> Result<i64, CompileError> {
    let s = r.as_slot().ok_or_else(|| CompileError::Internal {
        pass: "rv64_emit",
        message: format!("expected stack slot ref, got {r:?}"),
    })?;
    if s > fn_.slot {
        return Err(CompileError::Internal {
            pass: "rv64_emit",
            message: format!("slot {s} exceeds frame slot count {}", fn_.slot),
        });
    }
    if s < 0 {
        i64::from(s)
            .checked_neg()
            .and_then(|v| v.checked_mul(8))
            .ok_or_else(|| CompileError::InvalidInput {
                context: fn_.name.clone(),
                message: "stack parameter slot offset overflow".into(),
            })
    } else {
        (i64::from(fn_.slot) - i64::from(s))
            .checked_mul(-4)
            .ok_or_else(|| CompileError::InvalidInput {
                context: fn_.name.clone(),
                message: "stack local slot offset overflow".into(),
            })
    }
}

fn check_addr_support(sym: Sym, offset: i64) -> Result<(), CompileError> {
    match sym.kind {
        SymKind::ExtThr => Err(CompileError::UnsupportedTargetFeature {
            target: "rv64",
            feature: "extern thread unavailable on rv64".into(),
        }),
        SymKind::Ext if offset != 0 => Err(CompileError::UnsupportedTargetFeature {
            target: "rv64",
            feature: "extern with offset is not supported".into(),
        }),
        _ => Ok(()),
    }
}

fn emitaddr(sym: Sym, offset: i64, e: &mut EmitState<'_>) -> Result<(), CompileError> {
    check_addr_support(sym, offset)?;
    if !matches!(sym.kind, SymKind::Glo | SymKind::Ext) {
        return Err(CompileError::Internal {
            pass: "rv64_emit",
            message: format!("unexpected symbol kind {:?} in emitaddr", sym.kind),
        });
    }
    write!(e.out, "{}", e.emit_ctx.interner.resolve(sym.id))?;
    if offset != 0 {
        write!(e.out, "{offset:+}")?;
    }
    Ok(())
}

fn loadaddr(sym: Sym, offset: i64, rn: &str, e: &mut EmitState<'_>) -> Result<(), CompileError> {
    check_addr_support(sym, offset)?;
    match sym.kind {
        SymKind::Glo | SymKind::Ext => {
            let op = if sym.kind == SymKind::Ext {
                "lga"
            } else {
                "lla"
            };
            write!(e.out, "\t{op} {rn}, ")?;
            emitaddr(sym, offset, e)?;
            writeln!(e.out)?;
            Ok(())
        }
        SymKind::Thr => {
            let name = e.emit_ctx.interner.resolve(sym.id);
            let off = if offset != 0 {
                format!("{offset:+}")
            } else {
                String::new()
            };
            writeln!(e.out, "\tlui {rn}, %tprel_hi({name}){off}")?;
            writeln!(e.out, "\tadd {rn}, {rn}, tp, %tprel_add({name}){off}")?;
            writeln!(e.out, "\taddi {rn}, {rn}, %tprel_lo({name}){off}")?;
            Ok(())
        }
        SymKind::ExtThr => Err(CompileError::UnsupportedTargetFeature {
            target: "rv64",
            feature: "extern thread unavailable on rv64".into(),
        }),
    }
}

fn loadcon(con: Con, reg: u8, cls: ValCls, e: &mut EmitState<'_>) -> Result<(), CompileError> {
    let rn = rname(u32::from(reg))?;
    match con {
        Con::Addr { sym, offset } => loadaddr(sym, offset, rn, e),
        Con::Bits { bits, .. } => {
            let n = if cls.is_wide() {
                bits as i64
            } else {
                i64::from(bits as i32)
            };
            writeln!(e.out, "\tli {rn}, {n}")?;
            Ok(())
        }
        Con::Undef => Err(CompileError::Internal {
            pass: "rv64_emit",
            message: "undefined constant in loadcon".into(),
        }),
    }
}

fn fixmem(pr: &mut Ref, e: &mut EmitState<'_>) -> Result<(), CompileError> {
    match *pr {
        Ref::Con(cid) => {
            let con = e.fn_.cons[cid];
            if let Con::Addr { sym, .. } = con
                && sym.kind != SymKind::Glo
            {
                loadcon(con, T6, ValCls::Kl, e)?;
                *pr = Ref::Tmp(TmpId(u32::from(T6)));
            }
        }
        Ref::Slot(_) => {
            let s = slot_offset(*pr, e.fn_)?;
            if !(-2048..=2047).contains(&s) {
                writeln!(e.out, "\tli t6, {s}")?;
                writeln!(e.out, "\tadd t6, fp, t6")?;
                *pr = Ref::Tmp(TmpId(u32::from(T6)));
            }
        }
        _ => {}
    }
    Ok(())
}

fn emitf(fmt: &str, ins: &Ins, e: &mut EmitState<'_>) -> Result<(), CompileError> {
    write!(e.out, "\t")?;
    let mut iter = fmt.bytes();
    std::iter::from_fn(|| iter.next().map(|ch| emitf_step(ch, &mut iter, ins, e)))
        .try_for_each(|r| r)?;
    writeln!(e.out)?;
    Ok(())
}

fn emitf_step(
    ch: u8,
    iter: &mut std::str::Bytes<'_>,
    ins: &Ins,
    e: &mut EmitState<'_>,
) -> Result<(), CompileError> {
    if ch != b'%' {
        e.out.write_all(&[ch])?;
        return Ok(());
    }

    let spec = iter.next().ok_or_else(|| CompileError::Internal {
        pass: "rv64_emit",
        message: "truncated format escape".into(),
    })?;
    match spec {
        b'?' => {
            let scratch = if ins.cls.kbase() == 0 { "t6" } else { "ft11" };
            write!(e.out, "{scratch}")?;
        }
        b'k' => match ins.cls {
            ValCls::Kw => write!(e.out, "w")?,
            ValCls::Kl => {}
            ValCls::Ks => write!(e.out, "s")?,
            ValCls::Kd => write!(e.out, "d")?,
        },
        b'=' | b'0' => {
            let r = if spec == b'=' { ins.to } else { ins.arg[0] };
            let tid = r
                .as_tmp()
                .filter(|_| r.is_reg())
                .ok_or_else(|| CompileError::Internal {
                    pass: "rv64_emit",
                    message: format!("expected register operand, found {r:?}"),
                })?;
            write!(e.out, "{}", rname(tid.as_u32())?)?;
        }
        b'1' => match ins.arg[1] {
            Ref::Tmp(tid) if ins.arg[1].is_reg() => {
                write!(e.out, "{}", rname(tid.as_u32())?)?;
            }
            Ref::Con(cid) => {
                let Con::Bits { bits, .. } = e.fn_.cons[cid] else {
                    return Err(CompileError::Internal {
                        pass: "rv64_emit",
                        message: "non-bits constant in arg1".into(),
                    });
                };
                let v = bits as i64;
                if !(-2048..2048).contains(&v) {
                    return Err(CompileError::Internal {
                        pass: "rv64_emit",
                        message: format!("immediate {v} out of signed 12-bit range"),
                    });
                }
                write!(e.out, "{v}")?;
            }
            other => {
                return Err(CompileError::Internal {
                    pass: "rv64_emit",
                    message: format!("invalid second argument {other:?}"),
                });
            }
        },
        b'M' => {
            let idx_ch = iter.next().ok_or_else(|| CompileError::Internal {
                pass: "rv64_emit",
                message: "truncated memory escape".into(),
            })?;
            let r = match idx_ch {
                b'0' => ins.arg[0],
                b'1' => ins.arg[1],
                other => {
                    return Err(CompileError::Internal {
                        pass: "rv64_emit",
                        message: format!("invalid memory operand index {}", other as char),
                    });
                }
            };
            match r {
                Ref::Tmp(tid) if r.is_reg() => {
                    write!(e.out, "0({})", rname(tid.as_u32())?)?;
                }
                Ref::Con(cid) => {
                    let Con::Addr { sym, offset } = e.fn_.cons[cid] else {
                        return Err(CompileError::Internal {
                            pass: "rv64_emit",
                            message: "non-address constant in memory operand".into(),
                        });
                    };
                    emitaddr(sym, offset, e)?;
                    if ins.op.is_store() || (ins.op.is_load() && ins.cls.kbase() == 1) {
                        write!(e.out, ", t6")?;
                    }
                }
                Ref::Slot(_) => {
                    let offset = slot_offset(r, e.fn_)?;
                    if !(-2048..=2047).contains(&offset) {
                        return Err(CompileError::Internal {
                            pass: "rv64_emit",
                            message: format!("slot offset {offset} out of signed 12-bit range"),
                        });
                    }
                    write!(e.out, "{offset}(fp)")?;
                }
                other => {
                    return Err(CompileError::Internal {
                        pass: "rv64_emit",
                        message: format!("invalid address argument {other:?}"),
                    });
                }
            }
        }
        other => {
            return Err(CompileError::Internal {
                pass: "rv64_emit",
                message: format!("invalid format escape %{}", other as char),
            });
        }
    }
    Ok(())
}

fn emit_table(ins: &Ins, e: &mut EmitState<'_>) -> Result<(), CompileError> {
    let fmt = lookup_omap(ins.op, ins.cls).ok_or_else(|| CompileError::Internal {
        pass: "rv64_emit",
        message: format!("no rv64 omap entry for {:?}({:?})", ins.op, ins.cls),
    })?;
    emitf(fmt, ins, e)
}

#[inline]
const fn store_op_for_cls(cls: ValCls) -> Op {
    match cls {
        ValCls::Kw => Op::Storew,
        ValCls::Kl => Op::Storel,
        ValCls::Ks => Op::Stores,
        ValCls::Kd => Op::Stored,
    }
}

fn emit_slot_store_from_reg(
    reg: u8,
    cls: ValCls,
    mut dst: Ref,
    e: &mut EmitState<'_>,
) -> Result<(), CompileError> {
    fixmem(&mut dst, e)?;
    let store_ins = Ins::new(
        store_op_for_cls(cls),
        ValCls::Kw,
        Ref::None,
        Ref::Tmp(TmpId(u32::from(reg))),
        dst,
    );
    emit_table(&store_ins, e)
}

/// Lowers `Op::Copy` targeting a stack slot from another stack slot or constant using `t6`/`ft11`.
fn emit_copy_to_slot(
    cls: ValCls,
    dst: Ref,
    src: Ref,
    e: &mut EmitState<'_>,
) -> Result<(), CompileError> {
    let dst_off = slot_offset(dst, e.fn_)?;
    let dst_in_range = (-2048..=2047).contains(&dst_off);
    match src {
        Ref::Slot(_) => {
            let mut src_mem = src;
            fixmem(&mut src_mem, e)?;
            if cls.kbase() == 0 && dst_in_range {
                let ld = Ins::new(
                    Op::Load,
                    cls,
                    Ref::Tmp(TmpId(u32::from(T6))),
                    src_mem,
                    Ref::None,
                );
                emit_table(&ld, e)?;
                emit_slot_store_from_reg(T6, cls, dst, e)
            } else {
                // Use `ft11` so `fixmem` on an out-of-range destination offset cannot clobber `t6`.
                let fp_cls = if cls.is_wide() {
                    ValCls::Kd
                } else {
                    ValCls::Ks
                };
                let ld = Ins::new(
                    Op::Load,
                    fp_cls,
                    Ref::Tmp(TmpId(u32::from(FT11))),
                    src_mem,
                    Ref::None,
                );
                emit_table(&ld, e)?;
                emit_slot_store_from_reg(FT11, fp_cls, dst, e)
            }
        }
        Ref::Con(cid) => {
            let con = e.fn_.cons[cid];
            if cls.kbase() == 0 {
                loadcon(con, T6, cls, e)?;
                if dst_in_range {
                    emit_slot_store_from_reg(T6, cls, dst, e)
                } else {
                    let (fp_cls, fmv) = if cls.is_wide() {
                        (ValCls::Kd, "fmv.d.x")
                    } else {
                        (ValCls::Ks, "fmv.w.x")
                    };
                    writeln!(e.out, "\t{fmv} ft11, t6")?;
                    emit_slot_store_from_reg(FT11, fp_cls, dst, e)
                }
            } else {
                let int_cls = if cls.is_wide() {
                    ValCls::Kl
                } else {
                    ValCls::Kw
                };
                loadcon(con, T6, int_cls, e)?;
                let fmv = if cls.is_wide() { "fmv.d.x" } else { "fmv.w.x" };
                writeln!(e.out, "\t{fmv} ft11, t6")?;
                emit_slot_store_from_reg(FT11, cls, dst, e)
            }
        }
        Ref::Tmp(_) if src.is_reg() => {
            let mut dst_mem = dst;
            fixmem(&mut dst_mem, e)?;
            let store_ins = Ins::new(store_op_for_cls(cls), ValCls::Kw, Ref::None, src, dst_mem);
            emit_table(&store_ins, e)
        }
        other => Err(CompileError::Internal {
            pass: "rv64_emit",
            message: format!("invalid source {other:?} for copy into stack slot"),
        }),
    }
}

fn emitins(ins: Ins, e: &mut EmitState<'_>) -> Result<(), CompileError> {
    match ins.op {
        Op::Nop => Ok(()),
        Op::Copy => {
            if ins.to == ins.arg[0] {
                return Ok(());
            }
            if matches!(ins.to, Ref::Slot(_)) {
                return emit_copy_to_slot(ins.cls, ins.to, ins.arg[0], e);
            }
            let dst_tid = ins.to.as_tmp().filter(|_| ins.to.is_reg()).ok_or_else(|| {
                CompileError::Internal {
                    pass: "rv64_emit",
                    message: format!(
                        "copy destination must be register or slot, got {:?}",
                        ins.to
                    ),
                }
            })?;
            match ins.arg[0] {
                Ref::Con(cid) => loadcon(e.fn_.cons[cid], dst_tid.as_u32() as u8, ins.cls, e),
                Ref::Slot(_) => {
                    let mut load_ins = Ins::new(Op::Load, ins.cls, ins.to, ins.arg[0], Ref::None);
                    fixmem(&mut load_ins.arg[0], e)?;
                    emit_table(&load_ins, e)
                }
                Ref::Tmp(_) if ins.arg[0].is_reg() => emit_table(&ins, e),
                other => Err(CompileError::Internal {
                    pass: "rv64_emit",
                    message: format!("invalid copy source {other:?}"),
                }),
            }
        }
        Op::Addr => {
            let dst_tid = ins.to.as_tmp().filter(|_| ins.to.is_reg()).ok_or_else(|| {
                CompileError::Internal {
                    pass: "rv64_emit",
                    message: format!("addr destination must be register, got {:?}", ins.to),
                }
            })?;
            let rn = rname(dst_tid.as_u32())?;
            let s = slot_offset(ins.arg[0], e.fn_)?;
            if (-2048..=2047).contains(&s) {
                writeln!(e.out, "\tadd {rn}, fp, {s}")?;
            } else {
                writeln!(e.out, "\tli {rn}, {s}")?;
                writeln!(e.out, "\tadd {rn}, fp, {rn}")?;
            }
            Ok(())
        }
        Op::Call => match ins.arg[0] {
            Ref::Con(cid) => {
                let Con::Addr { sym, offset } = e.fn_.cons[cid] else {
                    return Err(CompileError::Internal {
                        pass: "rv64_emit",
                        message: "invalid non-address call target".into(),
                    });
                };
                check_addr_support(sym, offset)?;
                if sym.kind.is_thr() || offset != 0 {
                    return Err(CompileError::Internal {
                        pass: "rv64_emit",
                        message: "invalid call argument".into(),
                    });
                }
                writeln!(e.out, "\tcall {}", e.emit_ctx.interner.resolve(sym.id))?;
                Ok(())
            }
            Ref::Tmp(_) if ins.arg[0].is_reg() => emitf("jalr %0", &ins, e),
            other => Err(CompileError::Internal {
                pass: "rv64_emit",
                message: format!("invalid call argument {other:?}"),
            }),
        },
        Op::Salloc => {
            emitf("sub sp, sp, %0", &ins, e)?;
            if ins.to != Ref::None {
                emitf("mv %=, sp", &ins, e)?;
            }
            Ok(())
        }
        Op::Dbgloc => {
            let line = ins.arg[0].as_int().unwrap_or(0) as u32;
            let col = ins.arg[1].as_int().unwrap_or(0) as u32;
            e.emit_ctx.emit_dbg_loc(line, col, e.out)?;
            Ok(())
        }
        _ => {
            let mut patched = ins;
            if patched.op.is_load() {
                fixmem(&mut patched.arg[0], e)?;
            } else if patched.op.is_store() {
                fixmem(&mut patched.arg[1], e)?;
            }
            emit_table(&patched, e)
        }
    }
}

#[inline]
fn blk_rpo_id(fn_: &Fn, bid: BlkId) -> Result<u32, CompileError> {
    fn_.blks[bid].rpo_id.ok_or_else(|| CompileError::Internal {
        pass: "rv64_emit",
        message: format!("block {:?} missing rpo_id during emission", bid),
    })
}

/// Emits complete RV64 ELF GAS assembly for `fn_` without mutating `fn_`.
pub fn rv64_emit_fn(
    fn_: &Fn,
    cfg: &CfgInfo,
    emit_ctx: &mut EmitContext,
    out: &mut dyn Write,
) -> Result<(), CompileError> {
    emit_ctx.emit_fn_lnk(&fn_.name, &fn_.lnk, out)?;

    if fn_.vararg {
        writeln!(out, "\tadd sp, sp, -64")?;
        (A0..=A7).try_for_each(|r| -> Result<(), CompileError> {
            writeln!(out, "\tsd {}, {}(sp)", rname(u32::from(r))?, 8 * (r - A0))?;
            Ok(())
        })?;
    }
    writeln!(out, "\tsd fp, -16(sp)")?;
    writeln!(out, "\tsd ra, -8(sp)")?;
    writeln!(out, "\tadd fp, sp, -16")?;

    let slot_bytes = i64::from(fn_.slot)
        .checked_mul(4)
        .and_then(|v| v.checked_add(16))
        .and_then(|v| v.checked_add(15))
        .ok_or_else(|| CompileError::InvalidInput {
            context: fn_.name.clone(),
            message: "stack frame size overflow".into(),
        })?
        & !15;
    let saved_regs: Vec<u8> = RV64_RCLOB
        .iter()
        .copied()
        .filter(|&r| (fn_.reg & (1u64 << r)) != 0)
        .collect();
    let frame = slot_bytes
        .checked_add((saved_regs.len() as i64) * 8)
        .and_then(|v| v.checked_add(15))
        .ok_or_else(|| CompileError::InvalidInput {
            context: fn_.name.clone(),
            message: "stack frame size overflow".into(),
        })?
        & !15;

    if frame <= 2048 {
        writeln!(out, "\tadd sp, sp, -{frame}")?;
    } else {
        writeln!(out, "\tli t6, {frame}\n\tsub sp, sp, t6")?;
    }
    saved_regs.iter().copied().enumerate().try_for_each(
        |(idx, r)| -> Result<(), CompileError> {
            let op = if r < FT0 { "sd" } else { "fsd" };
            writeln!(out, "\t{op} {}, {}(sp)", rname(u32::from(r))?, idx * 8)?;
            Ok(())
        },
    )?;

    let id0 = emit_ctx.bb_id_base;
    let mut e = EmitState { out, fn_, emit_ctx };

    let mut lbl = false;
    fn_.rpo.iter().copied().enumerate().try_for_each(
        |(rpo_idx, bid)| -> Result<(), CompileError> {
            let blk = &fn_.blks[bid];
            let next_bid = fn_.rpo.get(rpo_idx + 1).copied();
            let rpo_id = blk_rpo_id(fn_, bid)?;
            let npred = cfg.preds.get(bid).map_or(0, Vec::len);
            if lbl || npred > 1 {
                writeln!(e.out, ".L{}:", id0 + rpo_id)?;
            }

            blk.ins
                .iter()
                .copied()
                .try_for_each(|ins| emitins(ins, &mut e))?;

            lbl = true;
            match blk.jmp.kind {
                JmpKind::Hlt => {
                    writeln!(e.out, "\tebreak")?;
                }
                JmpKind::Ret0 => {
                    if fn_.dynalloc {
                        let f16 = frame - 16;
                        if f16 <= 2048 {
                            writeln!(e.out, "\tadd sp, fp, -{f16}")?;
                        } else {
                            writeln!(e.out, "\tli t6, {f16}\n\tsub sp, fp, t6")?;
                        }
                    }
                    saved_regs.iter().copied().enumerate().try_for_each(
                        |(idx, r)| -> Result<(), CompileError> {
                            let op = if r < FT0 { "ld" } else { "fld" };
                            writeln!(e.out, "\t{op} {}, {}(sp)", rname(u32::from(r))?, idx * 8)?;
                            Ok(())
                        },
                    )?;
                    let sp_restore = 16 + if fn_.vararg { 64 } else { 0 };
                    writeln!(
                        e.out,
                        "\tadd sp, fp, {sp_restore}\n\tld ra, 8(fp)\n\tld fp, 0(fp)\n\tret"
                    )?;
                }
                JmpKind::Jmp => {
                    let s1 = blk.s1.ok_or_else(|| CompileError::Internal {
                        pass: "rv64_emit",
                        message: "jmp block missing successor".into(),
                    })?;
                    if Some(s1) != next_bid {
                        writeln!(e.out, "\tj .L{}", id0 + blk_rpo_id(fn_, s1)?)?;
                    } else {
                        lbl = false;
                    }
                }
                JmpKind::Jnz => {
                    let (s1, s2, neg) = if blk.s2 == next_bid {
                        (blk.s2, blk.s1, true)
                    } else {
                        (blk.s1, blk.s2, false)
                    };
                    let s1_id = s1.ok_or_else(|| CompileError::Internal {
                        pass: "rv64_emit",
                        message: "jnz block missing primary successor".into(),
                    })?;
                    let s2_id = s2.ok_or_else(|| CompileError::Internal {
                        pass: "rv64_emit",
                        message: "jnz block missing alternate successor".into(),
                    })?;
                    let cond_reg = match blk.jmp.arg {
                        Ref::Slot(_) => {
                            let mut mem = blk.jmp.arg;
                            fixmem(&mut mem, &mut e)?;
                            let ld = Ins::new(
                                Op::Load,
                                ValCls::Kw,
                                Ref::Tmp(TmpId(u32::from(T6))),
                                mem,
                                Ref::None,
                            );
                            emit_table(&ld, &mut e)?;
                            T6
                        }
                        Ref::Tmp(tid) if blk.jmp.arg.is_reg() => tid.as_u32() as u8,
                        other => {
                            return Err(CompileError::Internal {
                                pass: "rv64_emit",
                                message: format!(
                                    "jnz condition must be reg or slot, got {other:?}"
                                ),
                            });
                        }
                    };
                    writeln!(
                        e.out,
                        "\tb{}z {}, .L{}",
                        if neg { "ne" } else { "eq" },
                        rname(u32::from(cond_reg))?,
                        id0 + blk_rpo_id(fn_, s2_id)?
                    )?;
                    if Some(s1_id) != next_bid {
                        writeln!(e.out, "\tj .L{}", id0 + blk_rpo_id(fn_, s1_id)?)?;
                    } else {
                        lbl = false;
                    }
                }
                other => {
                    return Err(CompileError::Internal {
                        pass: "rv64_emit",
                        message: format!("unexpected jump kind {other:?} in rv64_emit_fn"),
                    });
                }
            }
            Ok(())
        },
    )?;

    emit_ctx.bb_id_base = emit_ctx
        .bb_id_base
        .checked_add(fn_.rpo.len() as u32)
        .ok_or_else(|| CompileError::InvalidInput {
            context: fn_.name.clone(),
            message: "basic block label id overflow".into(),
        })?;
    emit_ctx.elf_emit_fn_fin(&fn_.name, out)?;
    Ok(())
}
