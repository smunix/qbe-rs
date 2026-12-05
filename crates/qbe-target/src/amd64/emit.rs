//! AMD64 GAS emission for SysV ELF, Apple Mach-O, and Windows x64 PE/COFF (`amd64/emit.c`).

use std::io::Write;

use qbe_ir::{
    Align, CfgInfo, CompileError, Con, EmitContext, Fn, Ins, JmpKind, MemId, N_CMP, N_CMP_I, Op,
    Ref, SymKind, TmpId, ValCls,
};

use crate::amd64::reg::{
    AMD64_SYSV_RCLOB, AMD64_SYSV_RSAVE, AMD64_WINABI_RCLOB, RBP, RSP, XMM0, XMM15,
};

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
#[repr(usize)]
enum RegSize {
    Long = 0,
    Word = 1,
    Short = 2,
    Byte = 3,
}

const CTOA: [[&str; 2]; N_CMP] = [
    ["z", "nz"], // Ieq
    ["nz", "z"], // Ine
    ["ge", "l"], // Isge
    ["g", "le"], // Isgt
    ["le", "g"], // Isle
    ["l", "ge"], // Islt
    ["ae", "b"], // Iuge
    ["a", "be"], // Iugt
    ["be", "a"], // Iule
    ["b", "ae"], // Iult
    ["z", "nz"], // Feq
    ["ae", "b"], // Fge
    ["a", "be"], // Fgt
    ["?", "?"],  // Fle (swapped to Fge in isel)
    ["?", "?"],  // Flt (swapped to Fgt in isel)
    ["nz", "z"], // Fne
    ["np", "p"], // Fo
    ["p", "np"], // Fuo
];

const GPR_NAMES: [[&str; 4]; 17] = [
    ["", "", "", ""],
    ["rax", "eax", "ax", "al"],
    ["rcx", "ecx", "cx", "cl"],
    ["rdx", "edx", "dx", "dl"],
    ["rsi", "esi", "si", "sil"],
    ["rdi", "edi", "di", "dil"],
    ["r8", "r8d", "r8w", "r8b"],
    ["r9", "r9d", "r9w", "r9b"],
    ["r10", "r10d", "r10w", "r10b"],
    ["r11", "r11d", "r11w", "r11b"],
    ["rbx", "ebx", "bx", "bl"],
    ["r12", "r12d", "r12w", "r12b"],
    ["r13", "r13d", "r13w", "r13b"],
    ["r14", "r14d", "r14w", "r14b"],
    ["r15", "r15d", "r15w", "r15b"],
    ["rbp", "ebp", "bp", "bpl"],
    ["rsp", "esp", "sp", "spl"],
];

const CLSTOA: [&str; 4] = ["l", "q", "ss", "sd"];

struct EmitState<'a> {
    out: &'a mut dyn Write,
    fn_: &'a Fn,
    emit_ctx: &'a mut EmitContext,
    is_apple: bool,
    is_windows: bool,
    as_loc: &'static str,
    as_sym: &'static str,
    fp: u8,
    fsz: u64,
    nclob: u64,
}

fn reg_name(reg: u32, sz: RegSize) -> Result<String, CompileError> {
    if reg >= u32::from(XMM0) && reg <= u32::from(XMM15) {
        return Ok(format!("xmm{}", reg - u32::from(XMM0)));
    }
    if reg >= 1 && (reg as usize) < GPR_NAMES.len() {
        return Ok(GPR_NAMES[reg as usize][sz as usize].to_owned());
    }
    Err(CompileError::Internal {
        pass: "amd64_emit",
        message: format!("invalid amd64 register id {reg}"),
    })
}

fn lookup_omap(op: Op, cls: ValCls) -> Option<&'static str> {
    let is_int = cls.kbase() == 0;
    match op {
        Op::Add => Some("+add%k %1, %="),
        Op::Sub => Some("-sub%k %1, %="),
        Op::And if is_int => Some("+and%k %1, %="),
        Op::Or if is_int => Some("+or%k %1, %="),
        Op::Xor if is_int => Some("+xor%k %1, %="),
        Op::Sar if is_int => Some("-sar%k %B1, %="),
        Op::Shr if is_int => Some("-shr%k %B1, %="),
        Op::Shl if is_int => Some("-shl%k %B1, %="),
        Op::Mul => Some(match cls {
            ValCls::Kw | ValCls::Kl => "+imul%k %1, %=",
            ValCls::Ks => "+mulss %1, %=",
            ValCls::Kd => "+mulsd %1, %=",
        }),
        Op::Div => Some("-div%k %1, %="),
        Op::Storel => Some("movq %L0, %M1"),
        Op::Storew => Some("movl %W0, %M1"),
        Op::Storeh => Some("movw %H0, %M1"),
        Op::Storeb => Some("movb %B0, %M1"),
        Op::Stores => Some("movss %S0, %M1"),
        Op::Stored => Some("movsd %D0, %M1"),
        Op::Load => Some("mov%k %M0, %="),
        Op::Loadsw => match cls {
            ValCls::Kl => Some("movslq %M0, %L="),
            ValCls::Kw => Some("movl %M0, %W="),
            _ => None,
        },
        Op::Loaduw if is_int => Some("movl %M0, %W="),
        Op::Loadsh if is_int => Some("movsw%k %M0, %="),
        Op::Loaduh if is_int => Some("movzw%k %M0, %="),
        Op::Loadsb if is_int => Some("movsb%k %M0, %="),
        Op::Loadub if is_int => Some("movzb%k %M0, %="),
        Op::Extsw if cls == ValCls::Kl => Some("movslq %W0, %L="),
        Op::Extuw if cls == ValCls::Kl => Some("movl %W0, %W="),
        Op::Extsh if is_int => Some("movsw%k %H0, %="),
        Op::Extuh if is_int => Some("movzw%k %H0, %="),
        Op::Extsb if is_int => Some("movsb%k %B0, %="),
        Op::Extub if is_int => Some("movzb%k %B0, %="),
        Op::Exts if cls == ValCls::Kd => Some("cvtss2sd %0, %="),
        Op::Truncd if cls == ValCls::Ks => Some("cvtsd2ss %0, %="),
        Op::Stosi if is_int => Some("cvttss2si%k %0, %="),
        Op::Dtosi if is_int => Some("cvttsd2si%k %0, %="),
        Op::Swtof => Some("cvtsi2%k %W0, %="),
        Op::Sltof => Some("cvtsi2%k %L0, %="),
        Op::Cast => Some(if is_int {
            "movq %D0, %L="
        } else {
            "movq %L0, %D="
        }),
        Op::Addr if is_int => Some("lea%k %M0, %="),
        Op::Swap if is_int => Some("xchg%k %0, %1"),
        Op::Sign => match cls {
            ValCls::Kl => Some("cqto"),
            ValCls::Kw => Some("cltd"),
            _ => None,
        },
        Op::Xdiv if is_int => Some("div%k %0"),
        Op::Xidiv if is_int => Some("idiv%k %0"),
        Op::Xcmp => Some(match cls {
            ValCls::Ks => "ucomiss %S0, %S1",
            ValCls::Kd => "ucomisd %D0, %D1",
            ValCls::Kw | ValCls::Kl => "cmp%k %0, %1",
        }),
        Op::Xtest if is_int => Some("test%k %0, %1"),
        Op::Flagieq if is_int => Some("setz %B=\n\tmovzb%k %B=, %="),
        Op::Flagine if is_int => Some("setnz %B=\n\tmovzb%k %B=, %="),
        Op::Flagisge if is_int => Some("setge %B=\n\tmovzb%k %B=, %="),
        Op::Flagisgt if is_int => Some("setg %B=\n\tmovzb%k %B=, %="),
        Op::Flagisle if is_int => Some("setle %B=\n\tmovzb%k %B=, %="),
        Op::Flagislt if is_int => Some("setl %B=\n\tmovzb%k %B=, %="),
        Op::Flagiuge if is_int => Some("setae %B=\n\tmovzb%k %B=, %="),
        Op::Flagiugt if is_int => Some("seta %B=\n\tmovzb%k %B=, %="),
        Op::Flagiule if is_int => Some("setbe %B=\n\tmovzb%k %B=, %="),
        Op::Flagiult if is_int => Some("setb %B=\n\tmovzb%k %B=, %="),
        Op::Flagfeq if is_int => Some("setz %B=\n\tmovzb%k %B=, %="),
        Op::Flagfge if is_int => Some("setae %B=\n\tmovzb%k %B=, %="),
        Op::Flagfgt if is_int => Some("seta %B=\n\tmovzb%k %B=, %="),
        Op::Flagfne if is_int => Some("setnz %B=\n\tmovzb%k %B=, %="),
        Op::Flagfo if is_int => Some("setnp %B=\n\tmovzb%k %B=, %="),
        Op::Flagfuo if is_int => Some("setp %B=\n\tmovzb%k %B=, %="),
        _ => None,
    }
}

fn slot_offset(r: Ref, e: &EmitState<'_>) -> Result<i64, CompileError> {
    let s = r.as_slot().ok_or_else(|| CompileError::Internal {
        pass: "amd64_emit",
        message: format!("expected stack slot ref, found {r:?}"),
    })?;
    if s > e.fn_.slot {
        return Err(CompileError::Internal {
            pass: "amd64_emit",
            message: format!("slot {s} exceeds fn.slot {}", e.fn_.slot),
        });
    }
    let s = i64::from(s);
    let fslot = i64::from(e.fn_.slot);
    let fsz = e.fsz as i64;
    let nclob = e.nclob as i64;
    if s < 0 {
        if e.fp == RSP {
            Ok(4 * -s - 8 + fsz + nclob * 8)
        } else {
            Ok(4 * -s)
        }
    } else if e.fp == RSP {
        Ok(4 * s + nclob * 8)
    } else if e.fn_.vararg {
        if e.is_windows {
            Ok(-4 * (fslot - s))
        } else {
            Ok(-176 - 4 * (fslot - s))
        }
    } else {
        Ok(-4 * (fslot - s))
    }
}

fn emitcon(con: &Con, e: &mut EmitState<'_>) -> Result<(), CompileError> {
    match *con {
        Con::Addr { sym, offset } => {
            if e.is_windows && sym.kind != SymKind::Glo {
                return Err(CompileError::UnsupportedTargetFeature {
                    target: "amd64_win",
                    feature: "extern/thread unsupported on amd64_win".into(),
                });
            }
            let l = e.emit_ctx.interner.resolve(sym.id);
            let pfx = if l.starts_with('"') { "" } else { e.as_sym };
            match sym.kind {
                SymKind::Thr => {
                    if e.is_apple {
                        return Err(CompileError::Internal {
                            pass: "amd64_emit",
                            message: "unlowered thread symbol in apple emitcon".into(),
                        });
                    }
                    write!(e.out, "%fs:{pfx}{l}@tpoff")?;
                }
                SymKind::Glo | SymKind::Ext => {
                    write!(e.out, "{pfx}{l}")?;
                }
                SymKind::ExtThr => {
                    return Err(CompileError::Internal {
                        pass: "amd64_emit",
                        message: "unlowered extern thread symbol in emitcon".into(),
                    });
                }
            }
            if offset != 0 {
                write!(e.out, "{offset:+}")?;
            }
            Ok(())
        }
        Con::Bits { bits, .. } => {
            write!(e.out, "{}", bits as i64)?;
            Ok(())
        }
        Con::Undef => Err(CompileError::Internal {
            pass: "amd64_emit",
            message: "undef constant in amd64 emitcon".into(),
        }),
    }
}

fn emit_mem(mid: MemId, e: &mut EmitState<'_>) -> Result<(), CompileError> {
    let mut m = e.fn_.mems[mid];
    if m.base.as_slot().is_some() {
        let off = Con::int(slot_offset(m.base, e)?);
        m.offset.add_con(&off, 1);
        m.base = Ref::Tmp(TmpId(u32::from(e.fp)));
    }
    if m.offset != Con::Undef {
        emitcon(&m.offset, e)?;
    }
    write!(e.out, "(")?;
    if let Some(base_tid) = m.base.as_tmp() {
        if !m.base.is_reg() {
            return Err(CompileError::Internal {
                pass: "amd64_emit",
                message: format!("unallocated mem base {:?}", m.base),
            });
        }
        write!(e.out, "%{}", reg_name(base_tid.as_u32(), RegSize::Long)?)?;
    } else if matches!(m.offset, Con::Addr { .. }) {
        write!(e.out, "%rip")?;
    }
    if let Some(idx_tid) = m.index.as_tmp() {
        if !m.index.is_reg() {
            return Err(CompileError::Internal {
                pass: "amd64_emit",
                message: format!("unallocated mem index {:?}", m.index),
            });
        }
        write!(
            e.out,
            ", %{}, {}",
            reg_name(idx_tid.as_u32(), RegSize::Long)?,
            m.scale
        )?;
    }
    write!(e.out, ")")?;
    Ok(())
}

fn getarg(spec: u8, ins: &Ins) -> Result<Ref, CompileError> {
    match spec {
        b'0' => Ok(ins.arg[0]),
        b'1' => Ok(ins.arg[1]),
        b'=' => Ok(ins.to),
        other => Err(CompileError::Internal {
            pass: "amd64_emit",
            message: format!("invalid arg letter {}", other as char),
        }),
    }
}

fn emitcopy(r1: Ref, r2: Ref, cls: ValCls, e: &mut EmitState<'_>) -> Result<(), CompileError> {
    emitins(Ins::new(Op::Copy, cls, r1, r2, Ref::None), e)
}

fn emit_ref(r: Ref, sz: RegSize, e: &mut EmitState<'_>) -> Result<(), CompileError> {
    match r {
        Ref::Tmp(tid) => {
            if !r.is_reg() {
                return Err(CompileError::Internal {
                    pass: "amd64_emit",
                    message: format!("unallocated temporary {r:?} in emit_ref"),
                });
            }
            write!(e.out, "%{}", reg_name(tid.as_u32(), sz)?)?;
            Ok(())
        }
        Ref::Slot(_) => {
            let s = slot_offset(r, e)?;
            write!(e.out, "{s}(%{})", reg_name(u32::from(e.fp), RegSize::Long)?)?;
            Ok(())
        }
        Ref::Mem(mid) => emit_mem(mid, e),
        Ref::Con(cid) => {
            let con = e.fn_.cons[cid];
            write!(e.out, "$")?;
            emitcon(&con, e)
        }
        other => Err(CompileError::Internal {
            pass: "amd64_emit",
            message: format!("unexpected ref {other:?} in amd64 emit_ref"),
        }),
    }
}

fn emitf(fmt: &str, ins: &mut Ins, e: &mut EmitState<'_>) -> Result<(), CompileError> {
    let rest = if let Some(stripped) = fmt.strip_prefix('+') {
        if ins.arg[1] == ins.to {
            ins.arg.swap(0, 1);
        }
        if ins.arg[1] == ins.to && ins.arg[0] != ins.to {
            return Err(CompileError::Internal {
                pass: "amd64_emit",
                message: "cannot convert to 2-address".into(),
            });
        }
        emitcopy(ins.to, ins.arg[0], ins.cls, e)?;
        stripped
    } else if let Some(stripped) = fmt.strip_prefix('-') {
        if ins.arg[1] == ins.to && ins.arg[0] != ins.to {
            return Err(CompileError::Internal {
                pass: "amd64_emit",
                message: "cannot convert to 2-address".into(),
            });
        }
        emitcopy(ins.to, ins.arg[0], ins.cls, e)?;
        stripped
    } else {
        fmt
    };

    write!(e.out, "\t")?;
    let mut iter = rest.bytes();
    std::iter::from_fn(|| {
        let ch = iter.next()?;
        Some(emitf_step(ch, &mut iter, ins, e))
    })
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
        pass: "amd64_emit",
        message: "truncated format escape".into(),
    })?;
    match spec {
        b'%' => {
            e.out.write_all(b"%")?;
        }
        b'k' => {
            write!(e.out, "{}", CLSTOA[ins.cls.as_idx()])?;
        }
        b'0' | b'1' | b'=' => {
            let sz = if ins.cls.is_wide() {
                RegSize::Long
            } else {
                RegSize::Word
            };
            let r = getarg(spec, ins)?;
            emit_ref(r, sz, e)?;
        }
        b'D' | b'S' | b'L' | b'W' | b'H' | b'B' => {
            let sz = match spec {
                b'D' | b'S' | b'L' => RegSize::Long,
                b'W' => RegSize::Word,
                b'H' => RegSize::Short,
                b'B' => RegSize::Byte,
                _ => unreachable!(),
            };
            let arg_ch = iter.next().ok_or_else(|| CompileError::Internal {
                pass: "amd64_emit",
                message: "truncated sized ref escape".into(),
            })?;
            let r = getarg(arg_ch, ins)?;
            emit_ref(r, sz, e)?;
        }
        b'M' => {
            let arg_ch = iter.next().ok_or_else(|| CompileError::Internal {
                pass: "amd64_emit",
                message: "truncated memory escape".into(),
            })?;
            let r = getarg(arg_ch, ins)?;
            match r {
                Ref::Mem(mid) => emit_mem(mid, e)?,
                Ref::Slot(_) => {
                    let s = slot_offset(r, e)?;
                    write!(e.out, "{s}(%{})", reg_name(u32::from(e.fp), RegSize::Long)?)?;
                }
                Ref::Con(cid) => {
                    let con = e.fn_.cons[cid];
                    emitcon(&con, e)?;
                    if matches!(con, Con::Addr { sym, .. } if sym.kind != SymKind::Thr) {
                        write!(e.out, "(%rip)")?;
                    }
                }
                Ref::Tmp(tid) => {
                    if !r.is_reg() {
                        return Err(CompileError::Internal {
                            pass: "amd64_emit",
                            message: format!("unallocated memory base {r:?}"),
                        });
                    }
                    write!(e.out, "(%{})", reg_name(tid.as_u32(), RegSize::Long)?)?;
                }
                other => {
                    return Err(CompileError::Internal {
                        pass: "amd64_emit",
                        message: format!("unexpected memory ref {other:?}"),
                    });
                }
            }
        }
        other => {
            return Err(CompileError::Internal {
                pass: "amd64_emit",
                message: format!("invalid format specifier %{}", other as char),
            });
        }
    }
    Ok(())
}

fn emit_table(ins: &mut Ins, e: &mut EmitState<'_>) -> Result<(), CompileError> {
    let fmt = lookup_omap(ins.op, ins.cls).ok_or_else(|| CompileError::Internal {
        pass: "amd64_emit",
        message: format!("no match for {}({:?})", ins.op.name(), ins.cls),
    })?;
    emitf(fmt, ins, e)
}

fn emitins(mut ins: Ins, e: &mut EmitState<'_>) -> Result<(), CompileError> {
    match ins.op {
        Op::Nop => Ok(()),
        Op::Mul => {
            if ins.arg[1].as_con().is_some() {
                ins.arg.swap(0, 1);
            }
            if ins.cls.kbase() == 0
                && ins.arg[0].as_con().is_some()
                && ins.arg[1].as_tmp().is_some()
            {
                return emitf("imul%k %0, %1, %=", &mut ins, e);
            }
            emit_table(&mut ins, e)
        }
        Op::Sub => {
            if ins.to == ins.arg[1] && ins.arg[0] != ins.to {
                emitins(Ins::new(Op::Neg, ins.cls, ins.to, ins.to, Ref::None), e)?;
                return emitf("add%k %0, %=", &mut ins, e);
            }
            emit_table(&mut ins, e)
        }
        Op::Neg => {
            if ins.to != ins.arg[0] {
                emitf("mov%k %0, %=", &mut ins, e)?;
            }
            if ins.cls.kbase() == 0 {
                emitf("neg%k %=", &mut ins, e)
            } else {
                let to_tid = ins.to.as_tmp().ok_or_else(|| CompileError::Internal {
                    pass: "amd64_emit",
                    message: format!("fp neg target must be register, found {:?}", ins.to),
                })?;
                let (suffix, mask) = match ins.cls {
                    ValCls::Ks => ('s', 0x8000_0000u64),
                    ValCls::Kd => ('d', 0x8000_0000_0000_0000u64),
                    _ => unreachable!(),
                };
                let pool_idx = e.emit_ctx.stash_bits(mask, 16);
                let rn = reg_name(to_tid.as_u32(), RegSize::Long)?;
                writeln!(
                    e.out,
                    "\txorp{suffix} {}fp{pool_idx}(%rip), %{rn}",
                    e.as_loc
                )?;
                Ok(())
            }
        }
        Op::Div => {
            if ins.to == ins.arg[1] {
                ins.arg[1] = Ref::Tmp(TmpId(u32::from(XMM15)));
                emitf("mov%k %=, %1", &mut ins, e)?;
                emitf("mov%k %0, %=", &mut ins, e)?;
                ins.arg[0] = ins.to;
            }
            emit_table(&mut ins, e)
        }
        Op::Copy => {
            if ins.to.as_mem().is_some() {
                return Err(CompileError::Internal {
                    pass: "amd64_emit",
                    message: "copy destination cannot be memory operand".into(),
                });
            }
            if ins.to.is_none() || ins.arg[0].is_none() || ins.to == ins.arg[0] {
                return Ok(());
            }
            if let Some(cid) = ins.arg[0].as_con() {
                let con = e.fn_.cons[cid];
                if ins.cls == ValCls::Kl
                    && let Con::Bits { bits, .. } = con
                {
                    let val = bits as i64;
                    if ins.to.is_reg() && (0..=i64::from(u32::MAX)).contains(&val) {
                        return emitf("movl %W0, %W=", &mut ins, e);
                    }
                    if ins.to.as_slot().is_some()
                        && (val < i64::from(i32::MIN) || val > i64::from(i32::MAX))
                    {
                        emitf("movl %0, %=", &mut ins, e)?;
                        return emitf("movl %0>>32, 4+%=", &mut ins, e);
                    }
                }
                if ins.to.is_reg() && matches!(con, Con::Addr { .. }) {
                    return emitf("lea%k %M0, %=", &mut ins, e);
                }
            }
            if ins.to.as_slot().is_some()
                && (ins.arg[0].as_slot().is_some() || ins.arg[0].as_mem().is_some())
            {
                ins.cls = if ins.cls.is_wide() {
                    ValCls::Kd
                } else {
                    ValCls::Ks
                };
                ins.arg[1] = Ref::Tmp(TmpId(u32::from(XMM15)));
                emitf("mov%k %0, %1", &mut ins, e)?;
                return emitf("mov%k %1, %=", &mut ins, e);
            }
            emitf("mov%k %0, %=", &mut ins, e)
        }
        Op::Addr => {
            let Some(cid) = ins.arg[0].as_con() else {
                return emit_table(&mut ins, e);
            };
            let Con::Addr { sym, offset } = e.fn_.cons[cid] else {
                return Err(CompileError::Internal {
                    pass: "amd64_emit",
                    message: "addr constant operand must be Con::Addr".into(),
                });
            };
            let to_tid = ins.to.as_tmp().filter(|_| ins.to.is_reg()).ok_or_else(|| {
                CompileError::Internal {
                    pass: "amd64_emit",
                    message: format!("addr target must be register, found {:?}", ins.to),
                }
            })?;
            let rn = reg_name(to_tid.as_u32(), RegSize::Long)?;
            let l = e.emit_ctx.interner.resolve(sym.id).to_owned();
            let pfx = if l.starts_with('"') { "" } else { e.as_sym };

            if e.is_apple && sym.kind.is_thr() {
                writeln!(e.out, "\tmovq {pfx}{l}@tlvp(%rip), %{rn}")?;
                return Ok(());
            }
            if e.is_windows && sym.kind != SymKind::Glo {
                return Err(CompileError::UnsupportedTargetFeature {
                    target: "amd64_win",
                    feature: "extern/thread unsupported on amd64_win".into(),
                });
            }
            match sym.kind {
                SymKind::Thr => {
                    emitf("movq %%fs:0, %L=", &mut ins, e)?;
                    write!(e.out, "\tleaq {pfx}{l}@tpoff")?;
                    if offset != 0 {
                        write!(e.out, "{offset:+}")?;
                    }
                    writeln!(e.out, "(%{rn}), %{rn}")?;
                    Ok(())
                }
                SymKind::ExtThr => {
                    if offset != 0 {
                        return Err(CompileError::Internal {
                            pass: "amd64_emit",
                            message: "extern thread symbol with non-zero offset".into(),
                        });
                    }
                    emitf("movq %%fs:0, %L=", &mut ins, e)?;
                    writeln!(e.out, "\taddq {pfx}{l}@gottpoff(%rip), %{rn}")?;
                    Ok(())
                }
                SymKind::Ext => {
                    if offset != 0 {
                        return Err(CompileError::Internal {
                            pass: "amd64_emit",
                            message: "extern symbol with non-zero offset".into(),
                        });
                    }
                    writeln!(e.out, "\tmovq {pfx}{l}@gotpcrel(%rip), %{rn}")?;
                    Ok(())
                }
                SymKind::Glo => emit_table(&mut ins, e),
            }
        }
        Op::Call => match ins.arg[0] {
            Ref::Con(cid) => {
                let con = e.fn_.cons[cid];
                // Win64 has no ELF PLT or TLS relocations; reject non-global targets before writing.
                if e.is_windows
                    && let Con::Addr { sym, .. } = con
                    && sym.kind != SymKind::Glo
                {
                    return Err(CompileError::UnsupportedTargetFeature {
                        target: "amd64_win",
                        feature: "extern/thread unsupported on amd64_win".into(),
                    });
                }
                write!(e.out, "\tcallq ")?;
                emitcon(&con, e)?;
                if let Con::Addr { sym, .. } = con
                    && sym.kind.is_ext()
                    && !e.is_apple
                {
                    write!(e.out, "@plt")?;
                }
                writeln!(e.out)?;
                Ok(())
            }
            Ref::Tmp(_) => emitf("callq *%L0", &mut ins, e),
            other => Err(CompileError::Internal {
                pass: "amd64_emit",
                message: format!("invalid call argument {other:?}"),
            }),
        },
        Op::Salloc => {
            if e.fp != RBP {
                return Err(CompileError::Internal {
                    pass: "amd64_emit",
                    message: "salloc requires rbp frame pointer".into(),
                });
            }
            emitf("subq %L0, %%rsp", &mut ins, e)?;
            if !ins.to.is_none() {
                emitcopy(ins.to, Ref::Tmp(TmpId(u32::from(RSP))), ValCls::Kl, e)?;
            }
            Ok(())
        }
        Op::Swap => {
            if ins.cls.kbase() == 0 {
                return emit_table(&mut ins, e);
            }
            let xmm15 = Ref::Tmp(TmpId(u32::from(XMM15)));
            emitcopy(xmm15, ins.arg[0], ins.cls, e)?;
            emitcopy(ins.arg[0], ins.arg[1], ins.cls, e)?;
            emitcopy(ins.arg[1], xmm15, ins.cls, e)
        }
        Op::Dbgloc => {
            let line = ins.arg[0].as_int().unwrap_or(0) as u32;
            let col = ins.arg[1].as_int().unwrap_or(0) as u32;
            e.emit_ctx.emit_dbg_loc(line, col, e.out)?;
            Ok(())
        }
        op if op.is_xsel() => {
            let cmp = op.xsel_cmp().ok_or_else(|| CompileError::Internal {
                pass: "amd64_emit",
                message: format!("invalid xsel opcode {op:?}"),
            })?;
            let [s0, s1] = CTOA[cmp.index()];
            if s0 == "?" || s1 == "?" {
                return Err(CompileError::Internal {
                    pass: "amd64_emit",
                    message: format!("unsupported xsel condition {cmp:?}"),
                });
            }
            if ins.to == ins.arg[1] {
                emitf(&format!("cmov{s0} %0, %="), &mut ins, e)
            } else {
                if ins.to != ins.arg[0] {
                    emitf("mov %0, %=", &mut ins, e)?;
                }
                emitf(&format!("cmov{s1} %1, %="), &mut ins, e)
            }
        }
        _ => emit_table(&mut ins, e),
    }
}

fn compute_framesz(fn_: &Fn, fp: u8, is_windows: bool, rclob: &[u8]) -> u64 {
    let o = if !fn_.leaf {
        rclob
            .iter()
            .copied()
            .fold(0u64, |acc, r| acc ^ (fn_.reg >> r))
            & 1
    } else {
        0
    };
    let mut f = ((fn_.slot.max(0) as u64) + 3) & !3;
    if f > 0 && fp == RSP && fn_.salign == Align::ALIGN16 {
        f += 2;
    }
    let vararg_save = if !is_windows && fn_.vararg { 176 } else { 0 };
    4 * f + 8 * o + vararg_save
}

/// Emits AMD64 GAS assembly for SysV ELF, Apple Mach-O, or Win64 PE/COFF without mutating `&Fn`.
#[allow(clippy::too_many_arguments)]
pub fn amd64_emit_fn(
    fn_: &Fn,
    cfg: &CfgInfo,
    emit_ctx: &mut EmitContext,
    is_apple: bool,
    is_windows: bool,
    as_loc: &'static str,
    as_sym: &'static str,
    out: &mut dyn Write,
) -> Result<(), CompileError> {
    emit_ctx.emit_fn_lnk(&fn_.name, &fn_.lnk, out)?;
    writeln!(out, "\tendbr64")?;

    if is_windows && fn_.vararg {
        writeln!(out, "\tmovq %rcx, 0x8(%rsp)")?;
        writeln!(out, "\tmovq %rdx, 0x10(%rsp)")?;
        writeln!(out, "\tmovq %r8, 0x18(%rsp)")?;
        writeln!(out, "\tmovq %r9, 0x20(%rsp)")?;
    }

    let fp = if !fn_.leaf || fn_.vararg || fn_.dynalloc {
        writeln!(out, "\tpushq %rbp\n\tmovq %rsp, %rbp")?;
        RBP
    } else {
        RSP
    };

    let rclob: &[u8] = if is_windows {
        &AMD64_WINABI_RCLOB
    } else {
        &AMD64_SYSV_RCLOB
    };
    let fsz = compute_framesz(fn_, fp, is_windows, rclob);
    if fsz != 0 {
        writeln!(out, "\tsubq ${fsz}, %rsp")?;
    }

    if !is_windows && fn_.vararg {
        AMD64_SYSV_RSAVE
            .iter()
            .copied()
            .take(6)
            .enumerate()
            .try_for_each(|(idx, r)| {
                let off = -176 + (idx as i32) * 8;
                writeln!(out, "\tmovq %{}, {off}(%rbp)", GPR_NAMES[r as usize][0])
            })?;
        (0..8).try_for_each(|n| {
            let off = -128 + n * 16;
            writeln!(out, "\tmovaps %xmm{n}, {off}(%rbp)")
        })?;
    }

    let id0 = emit_ctx.bb_id_base;
    let mut state = EmitState {
        out,
        fn_,
        emit_ctx,
        is_apple,
        is_windows,
        as_loc,
        as_sym,
        fp,
        fsz,
        nclob: 0,
    };

    rclob
        .iter()
        .copied()
        .filter(|&r| (fn_.reg & (1u64 << r)) != 0)
        .try_for_each(|r| -> Result<(), CompileError> {
            let mut itmp = Ins::new(
                Op::Nop,
                ValCls::Kl,
                Ref::None,
                Ref::Tmp(TmpId(u32::from(r))),
                Ref::None,
            );
            emitf("pushq %L0", &mut itmp, &mut state)?;
            state.nclob += 1;
            Ok(())
        })?;

    let mut lbl = false;
    fn_.rpo.iter().copied().enumerate().try_for_each(
        |(rpo_idx, bid)| -> Result<(), CompileError> {
            let blk = &fn_.blks[bid];
            let b_id = blk.rpo_id.unwrap_or(rpo_idx as u32);
            let next_bid = fn_.rpo.get(rpo_idx + 1).copied();

            if lbl || cfg.preds.get(bid).is_some_and(|preds| preds.len() > 1) {
                if !is_windows
                    && cfg.preds.get(bid).is_some_and(|preds| {
                        preds
                            .iter()
                            .any(|&p| fn_.blks[p].rpo_id.is_some_and(|pid| pid >= b_id))
                    })
                {
                    writeln!(state.out, ".p2align 4")?;
                }
                writeln!(state.out, "{}bb{}:", state.as_loc, id0 + b_id)?;
            }

            blk.ins
                .iter()
                .copied()
                .try_for_each(|ins| emitins(ins, &mut state))?;

            lbl = true;
            match blk.jmp.kind {
                JmpKind::Hlt => {
                    writeln!(state.out, "\tud2")?;
                }
                JmpKind::Ret0 => {
                    if fn_.dynalloc {
                        writeln!(
                            state.out,
                            "\tmovq %rbp, %rsp\n\tsubq ${}, %rsp",
                            state.fsz + state.nclob * 8
                        )?;
                    }
                    rclob
                        .iter()
                        .copied()
                        .rev()
                        .filter(|&r| (fn_.reg & (1u64 << r)) != 0)
                        .try_for_each(|r| -> Result<(), CompileError> {
                            let mut itmp = Ins::new(
                                Op::Nop,
                                ValCls::Kl,
                                Ref::None,
                                Ref::Tmp(TmpId(u32::from(r))),
                                Ref::None,
                            );
                            emitf("popq %L0", &mut itmp, &mut state)
                        })?;
                    if state.fp == RBP {
                        writeln!(state.out, "\tleave")?;
                    } else if state.fsz != 0 {
                        writeln!(state.out, "\taddq ${}, %rsp", state.fsz)?;
                    }
                    writeln!(state.out, "\tret")?;
                }
                JmpKind::Jmp => {
                    if blk.s1 != next_bid {
                        let s1 = blk.s1.ok_or_else(|| CompileError::Internal {
                            pass: "amd64_emit",
                            message: "jmp missing successor s1".into(),
                        })?;
                        let s1_id = fn_.blks[s1].rpo_id.ok_or_else(|| CompileError::Internal {
                            pass: "amd64_emit",
                            message: "jmp target missing rpo_id".into(),
                        })?;
                        writeln!(state.out, "\tjmp {}bb{}", state.as_loc, id0 + s1_id)?;
                    } else {
                        lbl = false;
                    }
                }
                other => {
                    let cmp = other.flag_cmp().ok_or_else(|| CompileError::Internal {
                        pass: "amd64_emit",
                        message: format!("unhandled jump {other:?}"),
                    })?;
                    let c = cmp.index();
                    let mut s1 = blk.s1;
                    let mut s2 = blk.s2;
                    let swap = next_bid == s2 || (is_windows && c >= N_CMP_I);
                    let pol = if swap {
                        std::mem::swap(&mut s1, &mut s2);
                        0usize
                    } else {
                        1usize
                    };
                    let mnem = CTOA[c][pol];
                    if mnem == "?" {
                        return Err(CompileError::Internal {
                            pass: "amd64_emit",
                            message: format!("unsupported branch condition {cmp:?}"),
                        });
                    }
                    let target_s2 = s2.ok_or_else(|| CompileError::Internal {
                        pass: "amd64_emit",
                        message: "flag jump missing s2 target".into(),
                    })?;
                    let s2_id =
                        fn_.blks[target_s2]
                            .rpo_id
                            .ok_or_else(|| CompileError::Internal {
                                pass: "amd64_emit",
                                message: "flag jump target missing rpo_id".into(),
                            })?;
                    writeln!(state.out, "\tj{mnem} {}bb{}", state.as_loc, id0 + s2_id)?;
                    if s1 != next_bid {
                        let target_s1 = s1.ok_or_else(|| CompileError::Internal {
                            pass: "amd64_emit",
                            message: "flag jump missing s1 target".into(),
                        })?;
                        let s1_id =
                            fn_.blks[target_s1]
                                .rpo_id
                                .ok_or_else(|| CompileError::Internal {
                                    pass: "amd64_emit",
                                    message: "flag jump target missing rpo_id".into(),
                                })?;
                        writeln!(state.out, "\tjmp {}bb{}", state.as_loc, id0 + s1_id)?;
                    } else {
                        lbl = false;
                    }
                }
            }
            Ok(())
        },
    )?;

    state.emit_ctx.bb_id_base += fn_.rpo.len() as u32;
    if !is_apple && !is_windows {
        state.emit_ctx.elf_emit_fn_fin(&fn_.name, state.out)?;
    }
    Ok(())
}
