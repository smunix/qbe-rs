//! Translation-unit assembly emission context, FP constant pool, DWARF table, and GAS emitters.

use std::io::{self, Write};

use crate::arena::SymId;
use crate::error::CompileError;
use crate::intern::StringInterner;
use crate::ir::{DataDef, DataItem, Lnk};
use crate::target_spec::TargetKind;

/// Pooled floating-point or SIMD constant entry emitted at translation-unit finish.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub struct FpConst {
    pub bits: u64,
    pub size: u8,
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum Section {
    Text,
    Data,
    Bss,
}

/// Session-scoped emission state replacing C QBE process-global `stash`, `file[]`, and `id0`.
#[derive(Clone, Debug)]
pub struct EmitContext {
    pub target: TargetKind,
    pub interner: StringInterner,
    pub fp_pool: Vec<FpConst>,
    pub dbg_files: Vec<SymId>,
    pub cur_dbg_file: u32,
    pub bb_id_base: u32,
}

impl EmitContext {
    #[inline]
    pub fn new(target: TargetKind) -> Self {
        Self::with_interner(target, StringInterner::new())
    }

    #[inline]
    pub fn with_interner(target: TargetKind, interner: StringInterner) -> Self {
        Self {
            target,
            interner,
            fp_pool: Vec::new(),
            dbg_files: Vec::new(),
            cur_dbg_file: 0,
            bb_id_base: 0,
        }
    }

    #[inline]
    fn sym_prefix(&self, name: &str) -> &'static str {
        if name.starts_with('"') {
            ""
        } else {
            self.target.as_sym()
        }
    }

    /// Deduplicates `(bits, size)` into the FP pool, reusing any existing entry with `size <= entry.size`.
    pub fn stash_bits(&mut self, bits: u64, size: u8) -> usize {
        assert!(matches!(size, 4 | 8 | 16));
        if let Some(idx) = self
            .fp_pool
            .iter()
            .position(|entry| size <= entry.size && entry.bits == bits)
        {
            return idx;
        }
        let idx = self.fp_pool.len();
        self.fp_pool.push(FpConst { bits, size });
        idx
    }

    fn emit_lnk(
        &self,
        name: &str,
        lnk: &Lnk,
        section: Section,
        out: &mut (impl Write + ?Sized),
    ) -> io::Result<()> {
        let pfx = self.sym_prefix(name);
        let (sec, sec_flags, sfx) = if self.target.is_apple() && lnk.thread {
            writeln!(out, ".section __DATA,__thread_vars,thread_local_variables")?;
            writeln!(out, "{pfx}{name}:")?;
            writeln!(out, "\t.quad __tlv_bootstrap")?;
            writeln!(out, "\t.quad 0")?;
            writeln!(out, "\t.quad {pfx}{name}$tlv$init\n")?;
            (
                Some("__DATA"),
                Some("__thread_data,thread_local_regular"),
                "$tlv$init",
            )
        } else {
            (lnk.sec.as_deref(), lnk.sec_flags.as_deref(), "")
        };

        if let Some(sec_name) = sec {
            write!(out, ".section {sec_name}")?;
            if let Some(flags) = sec_flags {
                write!(out, ",{flags}")?;
            }
            writeln!(out)?;
        } else {
            let default_sec = match (lnk.thread, section) {
                (false, Section::Text) => ".text",
                (false, Section::Data) => ".data",
                (false, Section::Bss) => ".bss",
                (true, Section::Text) => ".abort \"unreachable\"",
                (true, Section::Data) => ".section .tdata,\"awT\"",
                (true, Section::Bss) => ".section .tbss,\"awT\"",
            };
            writeln!(out, "{default_sec}")?;
        }

        if let Some(align) = lnk.align {
            writeln!(out, ".balign {}", align.bytes())?;
        }
        if lnk.export {
            writeln!(out, ".globl {pfx}{name}")?;
        }
        writeln!(out, "{pfx}{name}{sfx}:")
    }

    pub fn emit_fn_lnk(
        &self,
        name: &str,
        lnk: &Lnk,
        out: &mut (impl Write + ?Sized),
    ) -> io::Result<()> {
        self.emit_lnk(name, lnk, Section::Text, out)
    }

    fn sum_zero_bytes(items: &[DataItem], name: &str) -> Result<u64, CompileError> {
        items
            .iter()
            .filter_map(|item| match *item {
                DataItem::Zero(n) => Some(n),
                _ => None,
            })
            .try_fold(0u64, |acc, n| {
                acc.checked_add(n)
                    .ok_or_else(|| CompileError::InvalidInput {
                        context: "emit_dat".into(),
                        message: format!(
                            "zero-fill byte count overflow in data definition '{name}'"
                        ),
                    })
            })
    }

    /// Emits a global data definition, rejecting non-zero `common` data before writing any bytes.
    pub fn emit_dat(
        &mut self,
        dat: &DataDef,
        out: &mut (impl Write + ?Sized),
    ) -> Result<(), CompileError> {
        let first_non_zero = dat
            .items
            .iter()
            .position(|item| !matches!(item, DataItem::Zero(_)));

        if dat.lnk.common {
            if first_non_zero.is_some() {
                return Err(CompileError::InvalidInput {
                    context: "emit_dat".into(),
                    message: format!("invalid common data definition '{}'", dat.name),
                });
            }
            let zero = Self::sum_zero_bytes(&dat.items, &dat.name)?;
            let pfx = self.sym_prefix(&dat.name);
            write!(out, ".comm {pfx}{},{zero}", dat.name)?;
            if let Some(align) = dat.lnk.align {
                write!(out, ",{}", align.bytes())?;
            }
            writeln!(out)?;
            return Ok(());
        }

        let Some(first_idx) = first_non_zero else {
            let zero = Self::sum_zero_bytes(&dat.items, &dat.name)?;
            self.emit_lnk(&dat.name, &dat.lnk, Section::Bss, out)?;
            writeln!(out, "\t.fill {zero},1,0")?;
            return Ok(());
        };

        let leading_zero = Self::sum_zero_bytes(&dat.items[..first_idx], &dat.name)?;

        self.emit_lnk(&dat.name, &dat.lnk, Section::Data, out)?;
        if leading_zero > 0 {
            writeln!(out, "\t.fill {leading_zero},1,0")?;
        }

        dat.items[first_idx..]
            .iter()
            .try_for_each(|item| match item {
                DataItem::Zero(n) => writeln!(out, "\t.fill {n},1,0"),
                DataItem::Str(raw) => writeln!(out, "\t.ascii {raw}"),
                DataItem::SymRef {
                    width,
                    name,
                    offset,
                } => {
                    let pfx = self.sym_prefix(name);
                    writeln!(out, "{} {pfx}{name}{offset:+}", width.asm_decl())
                }
                DataItem::Int { width, val } => {
                    writeln!(out, "{} {}", width.asm_decl(), val & width.mask())
                }
            })?;
        Ok(())
    }

    fn emit_fp_pool(
        &mut self,
        sections: [&str; 3],
        out: &mut (impl Write + ?Sized),
    ) -> io::Result<()> {
        if self.fp_pool.is_empty() {
            return Ok(());
        }
        writeln!(out, "/* floating point constants */")?;
        let as_loc = self.target.as_loc();
        [4u32, 3, 2].into_iter().try_for_each(|lg| {
            let size = 1u8 << lg;
            let sec = sections[(lg - 2) as usize];
            self.fp_pool
                .iter()
                .enumerate()
                .filter(|(_, entry)| entry.size == size)
                .try_for_each(|(idx, entry)| {
                    write!(out, ".section {sec}\n.p2align {lg}\n{as_loc}fp{idx}:")?;
                    match lg {
                        4 => write!(out, "\n\t.quad {}\n\t.quad 0\n\n", entry.bits as i64),
                        3 => write!(
                            out,
                            "\n\t.quad {} /* {:.6} */\n\n",
                            entry.bits as i64,
                            f64::from_bits(entry.bits)
                        ),
                        _ => write!(
                            out,
                            "\n\t.int {} /* {:.6} */\n\n",
                            (entry.bits as u32) as i32,
                            f32::from_bits(entry.bits as u32)
                        ),
                    }
                })
        })?;
        self.fp_pool.clear();
        Ok(())
    }

    pub fn elf_emit_fn_fin(
        &self,
        fn_name: &str,
        out: &mut (impl Write + ?Sized),
    ) -> io::Result<()> {
        writeln!(out, ".type {fn_name}, @function")?;
        writeln!(out, ".size {fn_name}, .-{fn_name}")
    }

    pub fn elf_emit_fin(&mut self, out: &mut (impl Write + ?Sized)) -> io::Result<()> {
        self.emit_fp_pool([".rodata", ".rodata", ".rodata"], out)?;
        writeln!(out, ".section .note.GNU-stack,\"\",@progbits")
    }

    pub fn macho_emit_fin(&mut self, out: &mut (impl Write + ?Sized)) -> io::Result<()> {
        self.emit_fp_pool(
            [
                "__TEXT,__literal4,4byte_literals",
                "__TEXT,__literal8,8byte_literals",
                "__TEXT,__literal16,16byte_literals",
            ],
            out,
        )
    }

    pub fn pe_emit_fin(&mut self, out: &mut (impl Write + ?Sized)) -> io::Result<()> {
        self.emit_fp_pool([".rodata", ".rodata", ".rodata"], out)
    }

    pub fn emit_fin(&mut self, out: &mut (impl Write + ?Sized)) -> io::Result<()> {
        if self.target.is_apple() {
            self.macho_emit_fin(out)
        } else if self.target.is_windows() {
            self.pe_emit_fin(out)
        } else {
            self.elf_emit_fin(out)
        }
    }

    pub fn emit_dbg_file(&mut self, path: &str, out: &mut (impl Write + ?Sized)) -> io::Result<()> {
        let id = self.interner.intern(path);
        if let Some(pos) = self.dbg_files.iter().position(|&existing| existing == id) {
            self.cur_dbg_file = (pos as u32) + 1;
            return Ok(());
        }
        self.dbg_files.push(id);
        self.cur_dbg_file = self.dbg_files.len() as u32;
        writeln!(out, ".file {} {path}", self.cur_dbg_file)
    }

    pub fn emit_dbg_loc(
        &self,
        line: u32,
        col: u32,
        out: &mut (impl Write + ?Sized),
    ) -> io::Result<()> {
        if col != 0 {
            writeln!(out, "\t.loc {} {line} {col}", self.cur_dbg_file)
        } else {
            writeln!(out, "\t.loc {} {line}", self.cur_dbg_file)
        }
    }
}
