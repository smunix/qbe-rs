//! Constant folding for integer, IEEE-754 floating-point, and symbol-address operands (`fold.c`).

use qbe_ir::{CmpF, CmpI, CmpKind, CompileError, Con, FloatKind, Fn, Ins, Op, Ref, ValCls};

#[inline]
const fn con_bits(c: &Con) -> u64 {
    match *c {
        Con::Bits { bits, .. } => bits,
        Con::Addr { offset, .. } => offset as u64,
        Con::Undef => 0,
    }
}

#[inline]
const fn is_con(c: &Con, wide: bool, k: u64) -> bool {
    match *c {
        Con::Bits { bits, .. } => {
            if wide {
                bits == k
            } else {
                (bits as u32) == (k as u32)
            }
        }
        Con::Addr { .. } | Con::Undef => false,
    }
}

/// Folds an integer, comparison, extension, or address-offset operation (`fold.c:foldint`).
pub fn foldint(op: Op, wide: bool, cl: &Con, cr: &Con) -> Option<Con> {
    if matches!(cl, Con::Undef) || matches!(cr, Con::Undef) {
        return None;
    }

    let mut lu = con_bits(cl);
    let mut ru = con_bits(cr);
    let mut ls = lu as i64;
    let mut rs = ru as i64;

    let sym = match op {
        Op::Add => match (*cl, *cr) {
            (Con::Addr { .. }, Con::Addr { .. }) => return None,
            (Con::Addr { sym, .. }, _) => Some(sym),
            (_, Con::Addr { sym, .. }) => Some(sym),
            _ => None,
        },
        Op::Sub => match (*cl, *cr) {
            (Con::Addr { sym: s1, .. }, Con::Addr { sym: s2, .. }) => {
                if s1 == s2 {
                    None
                } else {
                    return None;
                }
            }
            (Con::Addr { sym, .. }, _) => Some(sym),
            (_, Con::Addr { .. }) => return None,
            _ => None,
        },
        _ => {
            if matches!(cl, Con::Addr { .. }) || matches!(cr, Con::Addr { .. }) {
                return None;
            }
            None
        }
    };

    if matches!(op, Op::Div | Op::Rem | Op::Udiv | Op::Urem) {
        if is_con(cr, wide, 0) {
            return None;
        }
        if matches!(op, Op::Div | Op::Rem) {
            let min_val = if wide {
                i64::MIN as u64
            } else {
                (i32::MIN as i64) as u64
            };
            if is_con(cr, wide, u64::MAX) && is_con(cl, wide, min_val) {
                return None;
            }
        }
    }

    let sh = (ru & if wide { 63 } else { 31 }) as u32;
    let x: u64 = match op {
        Op::Add => lu.wrapping_add(ru),
        Op::Sub => lu.wrapping_sub(ru),
        Op::Neg => lu.wrapping_neg(),
        Op::Div => {
            if wide {
                ls.wrapping_div(rs) as u64
            } else {
                (ls as i32).wrapping_div(rs as i32) as i64 as u64
            }
        }
        Op::Rem => {
            if wide {
                ls.wrapping_rem(rs) as u64
            } else {
                (ls as i32).wrapping_rem(rs as i32) as i64 as u64
            }
        }
        Op::Udiv => {
            if wide {
                lu / ru
            } else {
                ((lu as u32) / (ru as u32)) as u64
            }
        }
        Op::Urem => {
            if wide {
                lu % ru
            } else {
                ((lu as u32) % (ru as u32)) as u64
            }
        }
        Op::Mul => lu.wrapping_mul(ru),
        Op::And => lu & ru,
        Op::Or => lu | ru,
        Op::Xor => lu ^ ru,
        Op::Sar => {
            if wide {
                (ls >> sh) as u64
            } else {
                ((ls as i32) >> sh) as i64 as u64
            }
        }
        Op::Shr => {
            if wide {
                lu >> sh
            } else {
                ((lu as u32) >> sh) as u64
            }
        }
        Op::Shl => lu << sh,
        Op::Extsb => (lu as i8) as i64 as u64,
        Op::Extub => (lu as u8) as u64,
        Op::Extsh => (lu as i16) as i64 as u64,
        Op::Extuh => (lu as u16) as u64,
        Op::Extsw => (lu as i32) as i64 as u64,
        Op::Extuw => (lu as u32) as u64,
        Op::Stosi => {
            let s = f32::from_bits(lu as u32);
            if wide {
                (s as i64) as u64
            } else {
                (s as i32) as i64 as u64
            }
        }
        Op::Stoui => {
            let s = f32::from_bits(lu as u32);
            if wide { s as u64 } else { (s as u32) as u64 }
        }
        Op::Dtosi => {
            let d = f64::from_bits(lu);
            if wide {
                (d as i64) as u64
            } else {
                (d as i32) as i64 as u64
            }
        }
        Op::Dtoui => {
            let d = f64::from_bits(lu);
            if wide { d as u64 } else { (d as u32) as u64 }
        }
        Op::Cast => lu,
        _ => match op.is_cmp()? {
            (ValCls::Kw, CmpKind::Int(cmp)) => {
                // Sign-extending both 32-bit operands preserves signed and unsigned ordering.
                lu = (lu as i32) as i64 as u64;
                ru = (ru as i32) as i64 as u64;
                ls = lu as i64;
                rs = ru as i64;
                u64::from(fold_cmp_int(cmp, lu, ru, ls, rs))
            }
            (ValCls::Kl, CmpKind::Int(cmp)) => u64::from(fold_cmp_int(cmp, lu, ru, ls, rs)),
            (ValCls::Ks, CmpKind::Flt(cmp)) => {
                let lf = f32::from_bits(lu as u32);
                let rf = f32::from_bits(ru as u32);
                u64::from(fold_cmp_f32(cmp, lf, rf))
            }
            (ValCls::Kd, CmpKind::Flt(cmp)) => {
                let lf = f64::from_bits(lu);
                let rf = f64::from_bits(ru);
                u64::from(fold_cmp_f64(cmp, lf, rf))
            }
            _ => return None,
        },
    };

    Some(match sym {
        Some(sym) => Con::Addr {
            sym,
            offset: x as i64,
        },
        None => Con::Bits {
            bits: x,
            flt: FloatKind::Int,
        },
    })
}

#[inline]
const fn fold_cmp_int(cmp: CmpI, lu: u64, ru: u64, ls: i64, rs: i64) -> bool {
    match cmp {
        CmpI::Iule => lu <= ru,
        CmpI::Iult => lu < ru,
        CmpI::Isle => ls <= rs,
        CmpI::Islt => ls < rs,
        CmpI::Isgt => ls > rs,
        CmpI::Isge => ls >= rs,
        CmpI::Iugt => lu > ru,
        CmpI::Iuge => lu >= ru,
        CmpI::Ieq => lu == ru,
        CmpI::Ine => lu != ru,
    }
}

#[inline]
fn fold_cmp_f32(cmp: CmpF, l: f32, r: f32) -> bool {
    match cmp {
        CmpF::Fle => l <= r,
        CmpF::Flt => l < r,
        CmpF::Fgt => l > r,
        CmpF::Fge => l >= r,
        CmpF::Fne => l != r,
        CmpF::Feq => l == r,
        CmpF::Fo => l < r || l >= r,
        CmpF::Fuo => !(l < r || l >= r),
    }
}

#[inline]
fn fold_cmp_f64(cmp: CmpF, l: f64, r: f64) -> bool {
    match cmp {
        CmpF::Fle => l <= r,
        CmpF::Flt => l < r,
        CmpF::Fgt => l > r,
        CmpF::Fge => l >= r,
        CmpF::Fne => l != r,
        CmpF::Feq => l == r,
        CmpF::Fo => l < r || l >= r,
        CmpF::Fuo => !(l < r || l >= r),
    }
}

fn foldflt(op: Op, wide: bool, cl: &Con, cr: &Con) -> Result<Con, CompileError> {
    if !matches!(cl, Con::Bits { .. }) || !matches!(cr, Con::Bits { .. }) {
        return Err(CompileError::InvalidInput {
            context: "fold".to_owned(),
            message: format!("invalid address operand for '{}'", op.name()),
        });
    }
    let lu = con_bits(cl);
    let ru = con_bits(cr);
    if wide {
        let ld = f64::from_bits(lu);
        let rd = f64::from_bits(ru);
        let xd = match op {
            Op::Add => ld + rd,
            Op::Sub => ld - rd,
            Op::Neg => -ld,
            Op::Div => ld / rd,
            Op::Mul => ld * rd,
            Op::Swtof => (lu as i32) as f64,
            Op::Uwtof => (lu as u32) as f64,
            Op::Sltof => (lu as i64) as f64,
            Op::Ultof => lu as f64,
            Op::Exts => f32::from_bits(lu as u32) as f64,
            Op::Cast => ld,
            _ => {
                return Err(CompileError::Internal {
                    pass: "fold",
                    message: format!("unfoldable double operation '{}'", op.name()),
                });
            }
        };
        Ok(Con::Bits {
            bits: xd.to_bits(),
            flt: FloatKind::Double,
        })
    } else {
        let ls = f32::from_bits(lu as u32);
        let rs = f32::from_bits(ru as u32);
        let xs = match op {
            Op::Add => ls + rs,
            Op::Sub => ls - rs,
            Op::Neg => -ls,
            Op::Div => ls / rs,
            Op::Mul => ls * rs,
            Op::Swtof => (lu as i32) as f32,
            Op::Uwtof => (lu as u32) as f32,
            Op::Sltof => (lu as i64) as f32,
            Op::Ultof => lu as f32,
            Op::Truncd => f64::from_bits(lu) as f32,
            Op::Cast => ls,
            _ => {
                return Err(CompileError::Internal {
                    pass: "fold",
                    message: format!("unfoldable single operation '{}'", op.name()),
                });
            }
        };
        Ok(Con::Bits {
            bits: xs.to_bits() as u64,
            flt: FloatKind::Single,
        })
    }
}

/// Folds `op` over constant operands and interns the resulting constant in `fn_` (`fold.c:opfold`).
pub fn opfold(op: Op, cls: ValCls, cl: &Con, cr: &Con, fn_: &mut Fn) -> Result<Ref, CompileError> {
    let mut c = match cls {
        ValCls::Kw | ValCls::Kl => {
            let Some(folded) = foldint(op, cls == ValCls::Kl, cl, cr) else {
                return Ok(Ref::None);
            };
            folded
        }
        ValCls::Ks | ValCls::Kd => foldflt(op, cls == ValCls::Kd, cl, cr)?,
    };

    if !cls.is_wide() {
        match &mut c {
            Con::Bits { bits, .. } => *bits &= 0xffff_ffff,
            Con::Addr { offset, .. } => *offset = ((*offset as u64) & 0xffff_ffff) as i64,
            Con::Undef => {}
        }
    }

    Ok(Ref::Con(fn_.new_con(c)))
}

/// Attempts to constant-fold `ins`, returning `Ref::None` if not foldable (`fold.c:foldref`).
pub fn foldref(fn_: &mut Fn, ins: &Ins) -> Result<Ref, CompileError> {
    if ins.to.as_tmp().is_none() || !ins.op.flags().can_fold() {
        return Ok(Ref::None);
    }
    let Some(cl_id) = ins.arg[0].as_con() else {
        return Ok(Ref::None);
    };
    let rr = if ins.arg[1] == Ref::None {
        Ref::CON_Z
    } else {
        ins.arg[1]
    };
    let Some(cr_id) = rr.as_con() else {
        return Ok(Ref::None);
    };
    let cl = fn_.cons[cl_id];
    let cr = fn_.cons[cr_id];
    opfold(ins.op, ins.cls, &cl, &cr, fn_)
}
