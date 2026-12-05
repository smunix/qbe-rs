//! ARM64 GAS emission for ELF (`arm64`) and Mach-O (`arm64_apple`) (`arm64/emit.c`).

use std::io::Write;

use qbe_ir::{
    Align, CfgInfo, CompileError, Con, EmitContext, Fn, Ins, JmpKind, N_CMP, Op, Ref, SymKind,
    TmpId, ValCls,
};

use crate::arm64::reg::{ARM64_RCLOB, IP1, LR, R0, R18, SP, V0, V30, V31, arm64_logimm};

const CTOA: [[&str; 2]; N_CMP] = [
    ["eq", "ne"], // Ieq
    ["ne", "eq"], // Ine
    ["ge", "lt"], // Isge
    ["gt", "le"], // Isgt
    ["le", "gt"], // Isle
    ["lt", "ge"], // Islt
    ["cs", "cc"], // Iuge
    ["hi", "ls"], // Iugt
    ["ls", "hi"], // Iule
    ["cc", "cs"], // Iult
    ["eq", "ne"], // Feq
    ["ge", "lt"], // Fge
    ["gt", "le"], // Fgt
    ["ls", "hi"], // Fle
    ["mi", "pl"], // Flt
    ["ne", "eq"], // Fne
    ["vc", "vs"], // Fo
    ["vs", "vc"], // Fuo
];

struct EmitState<'a> {
    out: &'a mut dyn Write,
    fn_: &'a Fn,
    emit_ctx: &'a EmitContext,
    is_apple: bool,
    as_loc: &'static str,
    as_sym: &'static str,
    frame: u64,
    padding: u64,
}

fn lookup_omap(op: Op, cls: ValCls) -> Option<&'static str> {
    let is_int = cls.kbase() == 0;
    match op {
        Op::Add => Some(if is_int {
            "add %=, %0, %1"
        } else {
            "fadd %=, %0, %1"
        }),
        Op::Sub => Some(if is_int {
            "sub %=, %0, %1"
        } else {
            "fsub %=, %0, %1"
        }),
        Op::Neg => Some(if is_int { "neg %=, %0" } else { "fneg %=, %0" }),
        Op::And if is_int => Some("and %=, %0, %1"),
        Op::Or if is_int => Some("orr %=, %0, %1"),
        Op::Xor if is_int => Some("eor %=, %0, %1"),
        Op::Sar if is_int => Some("asr %=, %0, %1"),
        Op::Shr if is_int => Some("lsr %=, %0, %1"),
        Op::Shl if is_int => Some("lsl %=, %0, %1"),
        Op::Mul => Some(if is_int {
            "mul %=, %0, %1"
        } else {
            "fmul %=, %0, %1"
        }),
        Op::Div => Some(if is_int {
            "sdiv %=, %0, %1"
        } else {
            "fdiv %=, %0, %1"
        }),
        Op::Udiv if is_int => Some("udiv %=, %0, %1"),
        Op::Rem if is_int => Some("sdiv %?, %0, %1\n\tmsub\t%=, %?, %1, %0"),
        Op::Urem if is_int => Some("udiv %?, %0, %1\n\tmsub\t%=, %?, %1, %0"),
        Op::Copy => Some(if is_int { "mov %=, %0" } else { "fmov %=, %0" }),
        Op::Swap => Some(if is_int {
            "mov %?, %0\n\tmov\t%0, %1\n\tmov\t%1, %?"
        } else {
            "fmov %?, %0\n\tfmov\t%0, %1\n\tfmov\t%1, %?"
        }),
        Op::Storeb if cls == ValCls::Kw => Some("strb %W0, %M1"),
        Op::Storeh if cls == ValCls::Kw => Some("strh %W0, %M1"),
        Op::Storew if cls == ValCls::Kw => Some("str %W0, %M1"),
        Op::Storel if cls == ValCls::Kw => Some("str %L0, %M1"),
        Op::Stores if cls == ValCls::Kw => Some("str %S0, %M1"),
        Op::Stored if cls == ValCls::Kw => Some("str %D0, %M1"),
        Op::Loadsb if is_int => Some("ldrsb %=, %M0"),
        Op::Loadub if is_int => Some("ldrb %W=, %M0"),
        Op::Loadsh if is_int => Some("ldrsh %=, %M0"),
        Op::Loaduh if is_int => Some("ldrh %W=, %M0"),
        Op::Loadsw => match cls {
            ValCls::Kw => Some("ldr %=, %M0"),
            ValCls::Kl => Some("ldrsw %=, %M0"),
            _ => None,
        },
        Op::Loaduw if is_int => Some("ldr %W=, %M0"),
        Op::Load => Some("ldr %=, %M0"),
        Op::Extsb if is_int => Some("sxtb %=, %W0"),
        Op::Extub if is_int => Some("uxtb %W=, %W0"),
        Op::Extsh if is_int => Some("sxth %=, %W0"),
        Op::Extuh if is_int => Some("uxth %W=, %W0"),
        Op::Extsw if is_int => Some("sxtw %L=, %W0"),
        Op::Extuw if is_int => Some("mov %W=, %W0"),
        Op::Exts if cls == ValCls::Kd => Some("fcvt %=, %S0"),
        Op::Truncd if cls == ValCls::Ks => Some("fcvt %=, %D0"),
        Op::Cast => Some(match cls {
            ValCls::Kw => "fmov %=, %S0",
            ValCls::Kl => "fmov %=, %D0",
            ValCls::Ks => "fmov %=, %W0",
            ValCls::Kd => "fmov %=, %L0",
        }),
        Op::Stosi => Some("fcvtzs %=, %S0"),
        Op::Stoui => Some("fcvtzu %=, %S0"),
        Op::Dtosi => Some("fcvtzs %=, %D0"),
        Op::Dtoui => Some("fcvtzu %=, %D0"),
        Op::Swtof => Some("scvtf %=, %W0"),
        Op::Uwtof => Some("ucvtf %=, %W0"),
        Op::Sltof => Some("scvtf %=, %L0"),
        Op::Ultof => Some("ucvtf %=, %L0"),
        Op::Call if cls == ValCls::Kw => Some("blr %L0"),
        Op::Acmp if is_int => Some("cmp %0, %1"),
        Op::Acmn if is_int => Some("cmn %0, %1"),
        Op::Afcmp => Some("fcmpe %0, %1"),
        Op::Flagieq if is_int => Some("cset %=, eq"),
        Op::Flagine if is_int => Some("cset %=, ne"),
        Op::Flagisge if is_int => Some("cset %=, ge"),
        Op::Flagisgt if is_int => Some("cset %=, gt"),
        Op::Flagisle if is_int => Some("cset %=, le"),
        Op::Flagislt if is_int => Some("cset %=, lt"),
        Op::Flagiuge if is_int => Some("cset %=, cs"),
        Op::Flagiugt if is_int => Some("cset %=, hi"),
        Op::Flagiule if is_int => Some("cset %=, ls"),
        Op::Flagiult if is_int => Some("cset %=, cc"),
        Op::Flagfeq if is_int => Some("cset %=, eq"),
        Op::Flagfge if is_int => Some("cset %=, ge"),
        Op::Flagfgt if is_int => Some("cset %=, gt"),
        Op::Flagfle if is_int => Some("cset %=, ls"),
        Op::Flagflt if is_int => Some("cset %=, mi"),
        Op::Flagfne if is_int => Some("cset %=, ne"),
        Op::Flagfo if is_int => Some("cset %=, vc"),
        Op::Flagfuo if is_int => Some("cset %=, vs"),
        _ => None,
    }
}

fn rname(r: u32, cls: ValCls) -> Result<String, CompileError> {
    if r == u32::from(SP) {
        if cls != ValCls::Kl {
            return Err(CompileError::Internal {
                pass: "arm64_emit",
                message: format!("invalid class {cls:?} for sp"),
            });
        }
        return Ok("sp".into());
    }
    if r >= u32::from(R0) && r <= u32::from(LR) {
        let idx = r - u32::from(R0);
        return match cls {
            ValCls::Kw => Ok(format!("w{idx}")),
            ValCls::Kl => Ok(format!("x{idx}")),
            _ => Err(CompileError::Internal {
                pass: "arm64_emit",
                message: format!("invalid class {cls:?} for GPR x{idx}"),
            }),
        };
    }
    if r >= u32::from(V0) && r <= u32::from(V30) {
        let idx = r - u32::from(V0);
        return match cls {
            ValCls::Ks => Ok(format!("s{idx}")),
            ValCls::Kd => Ok(format!("d{idx}")),
            _ => Err(CompileError::Internal {
                pass: "arm64_emit",
                message: format!("invalid class {cls:?} for FPR v{idx}"),
            }),
        };
    }
    if r == V31 {
        return match cls {
            ValCls::Ks => Ok("s31".into()),
            ValCls::Kd => Ok("d31".into()),
            _ => Err(CompileError::Internal {
                pass: "arm64_emit",
                message: format!("invalid class {cls:?} for V31"),
            }),
        };
    }
    Err(CompileError::Internal {
        pass: "arm64_emit",
        message: format!("invalid register id {r}"),
    })
}

fn slot_offset(r: Ref, e: &EmitState<'_>) -> Result<u64, CompileError> {
    let s = r.as_slot().ok_or_else(|| CompileError::Internal {
        pass: "arm64_emit",
        message: format!("expected stack slot ref, found {r:?}"),
    })?;
    if s == -1 {
        Ok(16 + e.frame)
    } else if s < 0 {
        let base = if e.fn_.vararg && !e.is_apple {
            16 + e.frame + 192
        } else {
            16 + e.frame
        };
        Ok(base.wrapping_add((-(i64::from(s) + 2)) as u64))
    } else {
        Ok(16 + e.padding + 4 * (s as u64))
    }
}

fn emitf(fmt: &str, ins: &Ins, e: &mut EmitState<'_>) -> Result<(), CompileError> {
    write!(e.out, "\t")?;
    let mut sp = false;
    let mut iter = fmt.bytes();

    std::iter::from_fn(|| {
        let ch = iter.next()?;
        Some(emitf_step(ch, &mut iter, &mut sp, ins, e))
    })
    .try_for_each(|r| r)?;

    writeln!(e.out)?;
    Ok(())
}

fn emitf_step(
    ch: u8,
    iter: &mut std::str::Bytes<'_>,
    sp: &mut bool,
    ins: &Ins,
    e: &mut EmitState<'_>,
) -> Result<(), CompileError> {
    if ch != b'%' {
        if ch == b' ' && !*sp {
            write!(e.out, "\t")?;
            *sp = true;
        } else {
            e.out.write_all(&[ch])?;
        }
        return Ok(());
    }

    let mut k = ins.cls;
    let mut spec = iter.next().ok_or_else(|| CompileError::Internal {
        pass: "arm64_emit",
        message: "truncated format escape".into(),
    })?;
    if let Some(override_cls) = match spec {
        b'W' => Some(ValCls::Kw),
        b'L' => Some(ValCls::Kl),
        b'S' => Some(ValCls::Ks),
        b'D' => Some(ValCls::Kd),
        _ => None,
    } {
        k = override_cls;
        spec = iter.next().ok_or_else(|| CompileError::Internal {
            pass: "arm64_emit",
            message: "truncated format class escape".into(),
        })?;
    }

    match spec {
        b'?' => {
            let scratch = if k.kbase() == 0 { u32::from(IP1) } else { V31 };
            write!(e.out, "{}", rname(scratch, k)?)?;
        }
        b'=' | b'0' => {
            let r = if spec == b'=' { ins.to } else { ins.arg[0] };
            let tid = r.as_tmp().ok_or_else(|| CompileError::Internal {
                pass: "arm64_emit",
                message: format!("expected register operand, found {r:?}"),
            })?;
            if !r.is_reg() && tid.as_u32() != V31 {
                return Err(CompileError::Internal {
                    pass: "arm64_emit",
                    message: format!("unallocated temporary {r:?} in emitf"),
                });
            }
            write!(e.out, "{}", rname(tid.as_u32(), k)?)?;
        }
        b'1' => match ins.arg[1] {
            Ref::Tmp(tid) => {
                if !ins.arg[1].is_reg() {
                    return Err(CompileError::Internal {
                        pass: "arm64_emit",
                        message: format!("unallocated temporary {:?} in arg1", ins.arg[1]),
                    });
                }
                write!(e.out, "{}", rname(tid.as_u32(), k)?)?;
            }
            Ref::Con(cid) => {
                let Con::Bits { bits: n, .. } = e.fn_.cons[cid] else {
                    return Err(CompileError::Internal {
                        pass: "arm64_emit",
                        message: "non-bits constant in arg1".into(),
                    });
                };
                if (n >> 24) != 0 {
                    if !arm64_logimm(n, k) {
                        return Err(CompileError::Internal {
                            pass: "arm64_emit",
                            message: format!("invalid logical immediate {n:#x}"),
                        });
                    }
                    write!(e.out, "#{n}")?;
                } else if (n & 0xfff000) != 0 {
                    if (n & !0xfff000u64) != 0 {
                        return Err(CompileError::Internal {
                            pass: "arm64_emit",
                            message: format!("invalid shifted immediate {n:#x}"),
                        });
                    }
                    write!(e.out, "#{}, lsl #12", n >> 12)?;
                } else {
                    if (n & !0xfffu64) != 0 {
                        return Err(CompileError::Internal {
                            pass: "arm64_emit",
                            message: format!("invalid 12-bit immediate {n:#x}"),
                        });
                    }
                    write!(e.out, "#{n}")?;
                }
            }
            other => {
                return Err(CompileError::Internal {
                    pass: "arm64_emit",
                    message: format!("invalid second argument {other:?}"),
                });
            }
        },
        b'M' => {
            let target = iter.next().ok_or_else(|| CompileError::Internal {
                pass: "arm64_emit",
                message: "truncated memory operand escape".into(),
            })?;
            let r = match target {
                b'=' => ins.to,
                b'0' => ins.arg[0],
                b'1' => ins.arg[1],
                other => {
                    return Err(CompileError::Internal {
                        pass: "arm64_emit",
                        message: format!("invalid memory operand index {}", other as char),
                    });
                }
            };
            match r {
                Ref::Tmp(tid) => {
                    if !r.is_reg() {
                        return Err(CompileError::Internal {
                            pass: "arm64_emit",
                            message: format!("unallocated memory base {r:?}"),
                        });
                    }
                    write!(e.out, "[{}]", rname(tid.as_u32(), ValCls::Kl)?)?;
                }
                Ref::Slot(_) => {
                    write!(e.out, "[x29, {}]", slot_offset(r, e)?)?;
                }
                other => {
                    return Err(CompileError::Internal {
                        pass: "arm64_emit",
                        message: format!("unhandled memory ref {other:?}"),
                    });
                }
            }
        }
        other => {
            return Err(CompileError::Internal {
                pass: "arm64_emit",
                message: format!("invalid escape %{}", other as char),
            });
        }
    }
    Ok(())
}

fn loadaddr(con: &Con, rn: &str, e: &mut EmitState<'_>) -> Result<(), CompileError> {
    let Con::Addr { sym, offset } = *con else {
        return Err(CompileError::Internal {
            pass: "arm64_emit",
            message: "loadaddr called on non-address constant".into(),
        });
    };

    let l = e.emit_ctx.interner.resolve(sym.id);
    let pfx = if l.starts_with('"') { "" } else { e.as_sym };
    let off = if offset != 0 {
        format!("{offset:+}")
    } else {
        String::new()
    };

    match sym.kind {
        SymKind::Glo => {
            if e.is_apple {
                writeln!(e.out, "\tadrp\t{rn}, {pfx}{l}@page{off}")?;
                writeln!(e.out, "\tadd\t{rn}, {rn}, {pfx}{l}@pageoff{off}")?;
            } else {
                writeln!(e.out, "\tadrp\t{rn}, {pfx}{l}{off}")?;
                writeln!(e.out, "\tadd\t{rn}, {rn}, #:lo12:{pfx}{l}{off}")?;
            }
        }
        SymKind::ExtThr => {
            if !e.is_apple {
                return Err(CompileError::UnsupportedTargetFeature {
                    target: "arm64",
                    feature: "extern thread unavailable on arm64".into(),
                });
            }
            writeln!(e.out, "\tadrp\t{rn}, {pfx}{l}@tlvppage")?;
            writeln!(e.out, "\tldr\t{rn}, [{rn}, {pfx}{l}@tlvppageoff]")?;
        }
        SymKind::Thr => {
            if e.is_apple {
                writeln!(e.out, "\tadrp\t{rn}, {pfx}{l}@tlvppage")?;
                writeln!(e.out, "\tldr\t{rn}, [{rn}, {pfx}{l}@tlvppageoff]")?;
            } else {
                writeln!(e.out, "\tmrs\t{rn}, tpidr_el0")?;
                writeln!(
                    e.out,
                    "\tadd\t{rn}, {rn}, #:tprel_hi12:{pfx}{l}{off}, lsl #12"
                )?;
                writeln!(e.out, "\tadd\t{rn}, {rn}, #:tprel_lo12_nc:{pfx}{l}{off}")?;
            }
        }
        SymKind::Ext => {
            if offset != 0 {
                return Err(CompileError::Internal {
                    pass: "arm64_emit",
                    message: "extern symbol with non-zero offset in arm64 loadaddr".into(),
                });
            }
            if e.is_apple {
                writeln!(e.out, "\tadrp\t{rn}, {pfx}{l}@gotpage")?;
                writeln!(e.out, "\tldr\t{rn}, [{rn}, {pfx}{l}@gotpageoff]")?;
            } else {
                writeln!(e.out, "\tadrp\t{rn}, :got:{pfx}{l}")?;
                writeln!(e.out, "\tldr\t{rn}, [{rn}, #:got_lo12:{pfx}{l}]")?;
            }
        }
    }
    Ok(())
}

fn loadcon(con: &Con, reg: u32, cls: ValCls, e: &mut EmitState<'_>) -> Result<(), CompileError> {
    if matches!(con, Con::Addr { .. }) {
        let rn = rname(reg, ValCls::Kl)?;
        return loadaddr(con, &rn, e);
    }
    let Con::Bits { bits, .. } = *con else {
        return Err(CompileError::Internal {
            pass: "arm64_emit",
            message: "loadcon called on undef constant".into(),
        });
    };
    let w = cls.is_wide();
    let rn = rname(reg, cls)?;
    let mut n = bits as i64;
    if !w {
        n = i64::from(n as i32);
    }
    if (n | 0xffff) == -1 || arm64_logimm(n as u64, cls) {
        writeln!(e.out, "\tmov\t{rn}, #{n}")?;
    } else {
        writeln!(e.out, "\tmov\t{rn}, #{}", (n & 0xffff) as i32)?;
        let mut cur = n;
        [16u32, 32, 48]
            .into_iter()
            .try_for_each(|sh| -> Result<(), CompileError> {
                cur >>= 16;
                if cur == 0 || (!w && sh >= 32) {
                    return Ok(());
                }
                writeln!(
                    e.out,
                    "\tmovk\t{rn}, #{:#x}, lsl #{sh}",
                    (cur as u64) & 0xffff
                )?;
                Ok(())
            })?;
    }
    Ok(())
}

fn fixarg(
    pr: &mut Ref,
    sz: u8,
    scratch: Option<u8>,
    e: &mut EmitState<'_>,
) -> Result<bool, CompileError> {
    let r = *pr;
    if r.as_slot().is_some() {
        let s = slot_offset(r, e)?;
        if s > u64::from(sz) * 4095 {
            let Some(reg) = scratch else {
                return Ok(true);
            };
            let dst = Ref::Tmp(TmpId(u32::from(reg)));
            emitins(Ins::new(Op::Addr, ValCls::Kl, dst, r, Ref::None), e)?;
            *pr = dst;
        }
    }
    Ok(false)
}

fn emit_table(ins: &Ins, e: &mut EmitState<'_>) -> Result<(), CompileError> {
    let fmt = lookup_omap(ins.op, ins.cls).ok_or_else(|| CompileError::Internal {
        pass: "arm64_emit",
        message: format!("no omap match for {}({:?})", ins.op.name(), ins.cls),
    })?;
    emitf(fmt, ins, e)
}

fn emitins(mut ins: Ins, e: &mut EmitState<'_>) -> Result<(), CompileError> {
    match ins.op {
        Op::Nop => Ok(()),
        Op::Copy => {
            if ins.to == ins.arg[0] {
                return Ok(());
            }
            if ins.to.as_slot().is_some() {
                let dst_slot = ins.to;
                if !ins.arg[0].is_reg() {
                    let scratch = if ins.cls.kbase() == 0 {
                        u32::from(IP1)
                    } else {
                        V31
                    };
                    let mut load_tmp = ins;
                    load_tmp.to = Ref::Tmp(TmpId(scratch));
                    emitins(load_tmp, e)?;
                    ins.arg[0] = load_tmp.to;
                }
                ins.op = match ins.cls {
                    ValCls::Kw => Op::Storew,
                    ValCls::Kl => Op::Storel,
                    ValCls::Ks => Op::Stores,
                    ValCls::Kd => Op::Stored,
                };
                ins.cls = ValCls::Kw;
                ins.arg[1] = dst_slot;
                return emitins(ins, e);
            }
            let to_tid = ins.to.as_tmp().ok_or_else(|| CompileError::Internal {
                pass: "arm64_emit",
                message: format!("copy destination must be reg or slot, found {:?}", ins.to),
            })?;
            match ins.arg[0] {
                Ref::Con(cid) => loadcon(&e.fn_.cons[cid], to_tid.as_u32(), ins.cls, e),
                Ref::Slot(_) => {
                    ins.op = Op::Load;
                    emitins(ins, e)
                }
                _ => emit_table(&ins, e),
            }
        }
        Op::Addr => {
            let to_tid = ins.to.as_tmp().ok_or_else(|| CompileError::Internal {
                pass: "arm64_emit",
                message: "addr destination must be register".into(),
            })?;
            let rn = rname(to_tid.as_u32(), ValCls::Kl)?;
            let s = slot_offset(ins.arg[0], e)?;
            if s <= 4095 {
                writeln!(e.out, "\tadd\t{rn}, x29, #{s}")?;
            } else if s <= 65535 {
                writeln!(e.out, "\tmov\t{rn}, #{s}")?;
                writeln!(e.out, "\tadd\t{rn}, x29, {rn}")?;
            } else {
                writeln!(e.out, "\tmov\t{rn}, #{}", s & 0xffff)?;
                writeln!(e.out, "\tmovk\t{rn}, #{}, lsl #16", s >> 16)?;
                writeln!(e.out, "\tadd\t{rn}, x29, {rn}")?;
            }
            Ok(())
        }
        Op::Call => {
            let Some(cid) = ins.arg[0].as_con() else {
                return emit_table(&ins, e);
            };
            let Con::Addr { sym, offset: 0 } = e.fn_.cons[cid] else {
                return Err(CompileError::Internal {
                    pass: "arm64_emit",
                    message: "invalid call argument".into(),
                });
            };
            if sym.kind.is_thr() {
                return Err(CompileError::Internal {
                    pass: "arm64_emit",
                    message: "invalid thread-local call argument".into(),
                });
            }
            let l = e.emit_ctx.interner.resolve(sym.id);
            let pfx = if l.starts_with('"') { "" } else { e.as_sym };
            writeln!(e.out, "\tbl\t{pfx}{l}")?;
            Ok(())
        }
        Op::Salloc => {
            emitf("sub sp, sp, %0", &ins, e)?;
            if !ins.to.is_none() {
                emitf("mov %=, sp", &ins, e)?;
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
            if let Some(sz) = ins.load_size() {
                fixarg(&mut ins.arg[0], sz, Some(IP1), e)?;
            }
            if let Some(sz) = ins.store_size() {
                let scratch = if e.is_apple { None } else { Some(R18) };
                if fixarg(&mut ins.arg[1], sz, scratch, e)? {
                    if ins.arg[0] == Ref::Tmp(TmpId(u32::from(IP1))) {
                        let is_wide = matches!(ins.op, Op::Storel | Op::Stored);
                        let (fp_ch, gp_ch) = if is_wide { ('d', 'x') } else { ('s', 'w') };
                        writeln!(e.out, "\tfmov\t{fp_ch}31, {gp_ch}17")?;
                        ins.arg[0] = Ref::Tmp(TmpId(V31));
                        ins.op = if is_wide { Op::Stored } else { Op::Stores };
                    }
                    fixarg(&mut ins.arg[1], sz, Some(IP1), e)?;
                }
            }
            emit_table(&ins, e)
        }
    }
}

fn compute_frame(fn_: &Fn) -> (u64, u64) {
    let mut o = ARM64_RCLOB
        .iter()
        .copied()
        .filter(|&r| (fn_.reg & (1u64 << r)) != 0)
        .count() as u64;
    let raw_slot = fn_.slot.max(0) as u64;
    let f = (raw_slot + 3) & !3;
    o += o & 1;
    let padding = 4 * (f - raw_slot);
    let frame = 4 * f + 8 * o;
    (frame, padding)
}

/// Emits AArch64 GAS assembly for `fn_` without mutating `&Fn` (`arm64/emit.c:arm64_emitfn`).
pub fn arm64_emit_fn(
    fn_: &Fn,
    cfg: &CfgInfo,
    emit_ctx: &mut EmitContext,
    is_apple: bool,
    as_loc: &'static str,
    as_sym: &'static str,
    out: &mut dyn Write,
) -> Result<(), CompileError> {
    let mut lnk = fn_.lnk.clone();
    if is_apple {
        lnk.align = Some(Align::ALIGN4);
    }
    emit_ctx.emit_fn_lnk(&fn_.name, &lnk, out)?;
    writeln!(out, "\thint\t#34")?;

    let (frame, padding) = compute_frame(fn_);
    let id0 = emit_ctx.bb_id_base;

    let mut state = EmitState {
        out,
        fn_,
        emit_ctx,
        is_apple,
        as_loc,
        as_sym,
        frame,
        padding,
    };

    if fn_.vararg && !is_apple {
        (0..=7)
            .rev()
            .try_for_each(|n| writeln!(state.out, "\tstr\tq{n}, [sp, -16]!"))?;
        [6u8, 4, 2, 0]
            .into_iter()
            .try_for_each(|n| writeln!(state.out, "\tstp\tx{n}, x{}, [sp, -16]!", n + 1))?;
    }

    if state.frame + 16 <= 512 {
        writeln!(state.out, "\tstp\tx29, x30, [sp, -{}]!", state.frame + 16)?;
    } else if state.frame <= 4095 {
        writeln!(state.out, "\tsub\tsp, sp, #{}", state.frame)?;
        writeln!(state.out, "\tstp\tx29, x30, [sp, -16]!")?;
    } else if state.frame <= 65535 {
        writeln!(state.out, "\tmov\tx16, #{}", state.frame)?;
        writeln!(state.out, "\tsub\tsp, sp, x16")?;
        writeln!(state.out, "\tstp\tx29, x30, [sp, -16]!")?;
    } else {
        writeln!(state.out, "\tmov\tx16, #{}", state.frame & 0xffff)?;
        writeln!(state.out, "\tmovk\tx16, #{}, lsl #16", state.frame >> 16)?;
        writeln!(state.out, "\tsub\tsp, sp, x16")?;
        writeln!(state.out, "\tstp\tx29, x30, [sp, -16]!")?;
    }
    writeln!(state.out, "\tmov\tx29, sp")?;

    let mut save_slot = ((state.frame - state.padding) / 4) as i32;
    ARM64_RCLOB
        .iter()
        .copied()
        .filter(|&r| (fn_.reg & (1u64 << r)) != 0)
        .try_for_each(|r| -> Result<(), CompileError> {
            save_slot -= 2;
            let op = if r >= V0 { Op::Stored } else { Op::Storel };
            emitins(
                Ins::new(
                    op,
                    ValCls::Kw,
                    Ref::None,
                    Ref::Tmp(TmpId(u32::from(r))),
                    Ref::Slot(save_slot),
                ),
                &mut state,
            )
        })?;

    let mut lbl = false;
    fn_.rpo.iter().copied().enumerate().try_for_each(
        |(rpo_idx, bid)| -> Result<(), CompileError> {
            let blk = &fn_.blks[bid];
            let b_id = blk.rpo_id.unwrap_or(rpo_idx as u32);
            let next_bid = fn_.rpo.get(rpo_idx + 1).copied();
            if lbl || cfg.preds.get(bid).is_some_and(|preds| preds.len() > 1) {
                writeln!(state.out, "{}{}:", state.as_loc, id0 + b_id)?;
            }

            blk.ins
                .iter()
                .copied()
                .try_for_each(|ins| emitins(ins, &mut state))?;

            lbl = true;
            match blk.jmp.kind {
                JmpKind::Hlt => {
                    writeln!(state.out, "\tbrk\t#1000")?;
                }
                JmpKind::Ret0 => {
                    let mut rest_slot = ((state.frame - state.padding) / 4) as i32;
                    ARM64_RCLOB
                        .iter()
                        .copied()
                        .filter(|&r| (fn_.reg & (1u64 << r)) != 0)
                        .try_for_each(|r| -> Result<(), CompileError> {
                            rest_slot -= 2;
                            let cls = if r >= V0 { ValCls::Kd } else { ValCls::Kl };
                            emitins(
                                Ins::new(
                                    Op::Load,
                                    cls,
                                    Ref::Tmp(TmpId(u32::from(r))),
                                    Ref::Slot(rest_slot),
                                    Ref::None,
                                ),
                                &mut state,
                            )
                        })?;
                    if fn_.dynalloc {
                        writeln!(state.out, "\tmov sp, x29")?;
                    }
                    let mut o = state.frame + 16;
                    if fn_.vararg && !is_apple {
                        o += 192;
                    }
                    if o <= 504 {
                        writeln!(state.out, "\tldp\tx29, x30, [sp], {o}")?;
                    } else if o - 16 <= 4095 {
                        writeln!(state.out, "\tldp\tx29, x30, [sp], 16")?;
                        writeln!(state.out, "\tadd\tsp, sp, #{}", o - 16)?;
                    } else if o - 16 <= 65535 {
                        writeln!(state.out, "\tldp\tx29, x30, [sp], 16")?;
                        writeln!(state.out, "\tmov\tx16, #{}", o - 16)?;
                        writeln!(state.out, "\tadd\tsp, sp, x16")?;
                    } else {
                        writeln!(state.out, "\tldp\tx29, x30, [sp], 16")?;
                        writeln!(state.out, "\tmov\tx16, #{}", (o - 16) & 0xffff)?;
                        writeln!(state.out, "\tmovk\tx16, #{}, lsl #16", (o - 16) >> 16)?;
                        writeln!(state.out, "\tadd\tsp, sp, x16")?;
                    }
                    writeln!(state.out, "\tret")?;
                }
                JmpKind::Jmp => {
                    if blk.s1 != next_bid {
                        let s1 = blk.s1.ok_or_else(|| CompileError::Internal {
                            pass: "arm64_emit",
                            message: "jmp missing successor s1".into(),
                        })?;
                        let s1_id = fn_.blks[s1].rpo_id.ok_or_else(|| CompileError::Internal {
                            pass: "arm64_emit",
                            message: "jmp target missing rpo_id".into(),
                        })?;
                        writeln!(state.out, "\tb\t{}{}", state.as_loc, id0 + s1_id)?;
                    } else {
                        lbl = false;
                    }
                }
                kind => {
                    let cmp = kind.flag_cmp().ok_or_else(|| CompileError::Internal {
                        pass: "arm64_emit",
                        message: format!("unhandled jump {kind:?}"),
                    })?;
                    let (s1, s2, neg) = if next_bid == blk.s2 {
                        (blk.s2, blk.s1, 0usize)
                    } else {
                        (blk.s1, blk.s2, 1usize)
                    };
                    let s2_id = s2.and_then(|id| fn_.blks[id].rpo_id).ok_or_else(|| {
                        CompileError::Internal {
                            pass: "arm64_emit",
                            message: "conditional jump missing s2 target".into(),
                        }
                    })?;
                    writeln!(
                        state.out,
                        "\tb{}\t{}{}",
                        CTOA[cmp.index()][neg],
                        state.as_loc,
                        id0 + s2_id
                    )?;
                    if s1 != next_bid {
                        let s1_id = s1.and_then(|id| fn_.blks[id].rpo_id).ok_or_else(|| {
                            CompileError::Internal {
                                pass: "arm64_emit",
                                message: "conditional jump missing s1 target".into(),
                            }
                        })?;
                        writeln!(state.out, "\tb\t{}{}", state.as_loc, id0 + s1_id)?;
                    } else {
                        lbl = false;
                    }
                }
            }
            Ok(())
        },
    )?;

    emit_ctx.bb_id_base += fn_.rpo.len() as u32;
    if !is_apple {
        emit_ctx.elf_emit_fn_fin(&fn_.name, out)?;
    }
    Ok(())
}
