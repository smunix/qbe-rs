//! Two-stage target-agnostic QBE IL lexer, `chumsky::pratt` parser, desugaring, and type checker.

pub mod desugar;
pub mod lexer;
pub mod parser;
pub mod typecheck;

pub use lexer::{Kw, Token, lex, line_for_offset, parse_hex_f32, parse_hex_f64};
pub use parser::DataRefExpr;

use qbe_ir::{CompileError, Module, StringInterner};

/// Parses, desugars, and type-checks a QBE IL translation unit without target-register binding.
pub fn parse_module(
    src: &str,
    filename: &str,
    interner: &mut StringInterner,
) -> Result<Module, CompileError> {
    let tokens = lexer::lex(src, filename)?;
    let ast = parser::parse_tokens(&tokens, src, filename)?;
    desugar::lower_module(ast, src, filename, interner)
}

#[cfg(test)]
mod tests {
    use super::*;
    use itertools::Itertools;
    use qbe_ir::{
        Align, BlkId, Cls, CompileError, Con, ConId, DataDef, DataItem, DataWidth, Field,
        FieldKind, FloatKind, Ins, JmpKind, Lnk, ModuleItem, Op, ParseErrorKind, Ref,
        StringInterner, Sym, SymKind, TMP0, TmpId, Typ, TypId, ValCls,
    };
    use std::fs;
    use std::path::{Path, PathBuf};

    fn workspace_root() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .expect("crates/qbe-parse has workspace root ancestor")
            .to_path_buf()
    }

    fn sorted_ssa_files(dir: &Path) -> Vec<PathBuf> {
        fs::read_dir(dir)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", dir.display()))
            .map(|entry| entry.expect("dir entry").path())
            .filter(|path| {
                matches!(
                    path.extension().and_then(|ext| ext.to_str()),
                    Some("ssa" | "qbe")
                )
            })
            .sorted()
            .collect()
    }

    #[test]
    fn parse_all_77_vendored_corpus_files() {
        let dir = workspace_root().join("tests/fixtures/qbe");
        let files = sorted_ssa_files(&dir);
        assert_eq!(files.len(), 77);

        let mut interner = StringInterner::new();
        let expected_placeholders = vec![Cls::Kx; TMP0 as usize];

        let parsed_names: Vec<String> = files
            .iter()
            .map(|path| {
                let filename = path
                    .file_name()
                    .and_then(|n| n.to_str())
                    .expect("utf-8 fixture filename")
                    .to_string();
                let src = fs::read_to_string(path)
                    .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
                let module = parse_module(&src, &filename, &mut interner)
                    .unwrap_or_else(|e| panic!("parse_module failed on {filename}: {e}"));
                assert_eq!(module.filename, filename);

                module.items.iter().for_each(|item| {
                    if let ModuleItem::Func(fn_) = item {
                        assert!(!fn_.regs_bound);
                        assert_eq!(fn_.rpo, Vec::<BlkId>::new());
                        let placeholder_cls: Vec<Cls> =
                            (0..TMP0).map(|idx| fn_.tmps[TmpId(idx)].cls).collect();
                        assert_eq!(placeholder_cls, expected_placeholders);
                        assert_eq!(
                            fn_.cons[ConId(0)],
                            Con::Bits {
                                bits: 0xdead_dead,
                                flt: FloatKind::Int,
                            }
                        );
                        assert_eq!(
                            fn_.cons[ConId(1)],
                            Con::Bits {
                                bits: 0,
                                flt: FloatKind::Int,
                            }
                        );
                        fn_.blks.iter().for_each(|blk| {
                            assert_ne!(blk.jmp.kind, JmpKind::None);
                        });
                    }
                });
                filename
            })
            .collect();

        assert_eq!(parsed_names.len(), 77);
        assert_eq!(
            parsed_names
                .iter()
                .filter(|name| name.as_str() == "_slow.qbe")
                .count(),
            1
        );
    }

    #[test]
    fn parse_all_extension_fixtures() {
        let dir = workspace_root().join("tests/extensions");
        let files = sorted_ssa_files(&dir);
        let actual_filenames: Vec<String> = files
            .iter()
            .map(|p| {
                p.file_name()
                    .and_then(|n| n.to_str())
                    .expect("utf-8 extension filename")
                    .to_string()
            })
            .collect();
        assert_eq!(
            actual_filenames,
            vec![
                "alloc1_alloc2.ssa",
                "common_data.ssa",
                "dbg_file_loc.ssa",
                "extern_thread_order.ssa",
                "large_rle_type.ssa",
                "multifile_a.ssa",
                "multifile_b.ssa",
                "quoted_globals.ssa",
                "rv64_lp64d_d1_8th.ssa",
                "rv64_lp64d_dd_7th8th.ssa",
                "rv64_lp64d_fl_8th.ssa",
            ]
        );

        let mut interner = StringInterner::new();
        let modules: Vec<(String, Module)> = files
            .iter()
            .map(|path| {
                let name = path
                    .file_name()
                    .and_then(|n| n.to_str())
                    .expect("utf-8 filename")
                    .to_string();
                let src = fs::read_to_string(path).expect("read extension fixture");
                let m = parse_module(&src, &name, &mut interner)
                    .unwrap_or_else(|e| panic!("failed to parse {name}: {e}"));
                (name, m)
            })
            .collect();

        let find_mod = |target: &str| -> &Module {
            &modules
                .iter()
                .find(|(name, _)| name == target)
                .unwrap_or_else(|| panic!("missing module {target}"))
                .1
        };

        let dbg_mod = find_mod("dbg_file_loc.ssa");
        assert_eq!(dbg_mod.items.len(), 2);
        assert_eq!(
            dbg_mod.items[0],
            ModuleItem::DbgFile("\"dbg_file_loc.c\"".to_string())
        );
        match &dbg_mod.items[1] {
            ModuleItem::Func(fn_) => {
                assert_eq!(fn_.name, "dbg_add");
                let dbglocs: Vec<Ins> = fn_.blks[fn_.start]
                    .ins
                    .iter()
                    .copied()
                    .filter(|ins| ins.op == Op::Dbgloc)
                    .collect();
                assert_eq!(
                    dbglocs,
                    vec![
                        Ins::new(Op::Dbgloc, ValCls::Kw, Ref::None, Ref::Int(10), Ref::Int(4)),
                        Ins::new(Op::Dbgloc, ValCls::Kw, Ref::None, Ref::Int(11), Ref::Int(0)),
                    ]
                );
            }
            other => panic!("expected Func, got {other:?}"),
        }

        let comm_mod = find_mod("common_data.ssa");
        assert_eq!(
            comm_mod.items[0],
            ModuleItem::Data(DataDef {
                name: "comm_buf".to_string(),
                lnk: Lnk {
                    export: false,
                    thread: false,
                    common: true,
                    align: Some(Align::ALIGN8),
                    sec: None,
                    sec_flags: None,
                },
                items: vec![DataItem::Zero(16)],
            })
        );
        assert_eq!(
            comm_mod.items[1],
            ModuleItem::Data(DataDef {
                name: "empty_dat".to_string(),
                lnk: Lnk {
                    export: false,
                    thread: false,
                    common: false,
                    align: Some(Align::ALIGN8),
                    sec: None,
                    sec_flags: None,
                },
                items: vec![],
            })
        );

        let alloc_mod = find_mod("alloc1_alloc2.ssa");
        match &alloc_mod.items[0] {
            ModuleItem::Func(fn_) => {
                let allocs: Vec<(Op, ValCls, Option<i64>)> = fn_.blks[fn_.start]
                    .ins
                    .iter()
                    .filter(|ins| ins.op.is_alloc())
                    .map(|ins| (ins.op, ins.cls, fn_.is_con_bits(ins.arg[0])))
                    .collect();
                assert_eq!(
                    allocs,
                    vec![
                        (Op::Alloc4, ValCls::Kl, Some(4)),
                        (Op::Alloc4, ValCls::Kl, Some(8)),
                    ]
                );
            }
            other => panic!("expected Func, got {other:?}"),
        }

        let quoted_mod = find_mod("quoted_globals.ssa");
        assert_eq!(
            quoted_mod.items[0],
            ModuleItem::Data(DataDef {
                name: "\"raw.sym\"".to_string(),
                lnk: Lnk {
                    export: true,
                    thread: false,
                    common: false,
                    align: Some(Align::ALIGN4),
                    sec: None,
                    sec_flags: None,
                },
                items: vec![DataItem::Int {
                    width: DataWidth::Word,
                    val: 123,
                }],
            })
        );
        match &quoted_mod.items[1] {
            ModuleItem::Func(fn_) => {
                assert_eq!(fn_.name, "\"raw.fn\"");
                let load_ins = fn_.blks[fn_.start].ins[0];
                assert_eq!(load_ins.op, Op::Loadsw);
                assert_eq!(load_ins.cls, ValCls::Kw);
                let cid = load_ins.arg[0].as_con().expect("symbol con");
                let expected_sym_id = interner
                    .lookup("\"raw.sym\"")
                    .expect("quoted symbol interned");
                assert_eq!(
                    fn_.cons[cid],
                    Con::Addr {
                        sym: Sym {
                            kind: SymKind::Glo,
                            id: expected_sym_id,
                        },
                        offset: 0,
                    }
                );
            }
            other => panic!("expected Func, got {other:?}"),
        }

        let ext_mod = find_mod("extern_thread_order.ssa");
        let ext_fn_syms: Vec<(String, SymKind, String)> = ext_mod
            .items
            .iter()
            .map(|item| match item {
                ModuleItem::Func(fn_) => {
                    let copy_ins = fn_.blks[fn_.start].ins[0];
                    let cid = copy_ins.arg[0].as_con().expect("addr con");
                    match fn_.cons[cid] {
                        Con::Addr { sym, offset } => {
                            assert_eq!(offset, 0);
                            (
                                fn_.name.clone(),
                                sym.kind,
                                interner.resolve(sym.id).to_string(),
                            )
                        }
                        other => panic!("expected Con::Addr, got {other:?}"),
                    }
                }
                other => panic!("expected Func, got {other:?}"),
            })
            .collect();
        assert_eq!(
            ext_fn_syms,
            vec![
                (
                    "addr_ext_thr".to_string(),
                    SymKind::ExtThr,
                    "et_var".to_string()
                ),
                (
                    "addr_thr_ext".to_string(),
                    SymKind::ExtThr,
                    "et_var".to_string()
                ),
                ("addr_ext".to_string(), SymKind::Ext, "ext_var".to_string()),
            ]
        );

        let rle_mod = find_mod("large_rle_type.ssa");
        assert_eq!(rle_mod.types.len(), 1);
        assert_eq!(
            rle_mod.types[TypId(0)],
            Typ {
                name: "buf".to_string(),
                is_dark: false,
                is_union: false,
                align: Align::BYTE,
                size: 1_073_741_824,
                fields: vec![vec![Field {
                    kind: FieldKind::Byte,
                    len: 1,
                    count: 1_073_741_824,
                }]],
            }
        );

        let mfa = find_mod("multifile_a.ssa");
        assert_eq!(
            mfa.items[0],
            ModuleItem::DbgFile("\"multifile_a.c\"".to_string())
        );
        let mfb = find_mod("multifile_b.ssa");
        assert_eq!(
            mfb.items[0],
            ModuleItem::DbgFile("\"multifile_b.c\"".to_string())
        );

        let d1_mod = find_mod("rv64_lp64d_d1_8th.ssa");
        assert_eq!(d1_mod.types[TypId(0)].name, "d1");
        assert_eq!(d1_mod.types[TypId(0)].size, 8);
        let dd_mod = find_mod("rv64_lp64d_dd_7th8th.ssa");
        assert_eq!(dd_mod.types[TypId(0)].name, "dd");
        assert_eq!(dd_mod.types[TypId(0)].size, 16);
        let fl_mod = find_mod("rv64_lp64d_fl_8th.ssa");
        assert_eq!(fl_mod.types[TypId(0)].name, "fl");
        assert_eq!(fl_mod.types[TypId(0)].size, 16);
        match &fl_mod.items[0] {
            ModuleItem::Func(fn_) => {
                let load_ops: Vec<(Op, ValCls)> = fn_.blks[fn_.start]
                    .ins
                    .iter()
                    .filter(|ins| ins.op.is_load())
                    .map(|ins| (ins.op, ins.cls))
                    .collect();
                assert_eq!(
                    load_ops,
                    vec![(Op::Load, ValCls::Ks), (Op::Load, ValCls::Kl)]
                );
            }
            other => panic!("expected Func, got {other:?}"),
        }
    }

    #[test]
    fn parse_pratt_data_offset_validation() {
        let mut interner = StringInterner::new();
        let valid_src = "data $x = { l $a + -4, l $b + 16 $c, b \"hi\" 0, }\n";
        let valid = parse_module(valid_src, "pratt_ok.ssa", &mut interner)
            .expect("valid data offset parses");
        assert_eq!(
            valid.items,
            vec![ModuleItem::Data(DataDef {
                name: "x".to_string(),
                lnk: Lnk {
                    export: false,
                    thread: false,
                    common: false,
                    align: Some(Align::ALIGN8),
                    sec: None,
                    sec_flags: None,
                },
                items: vec![
                    DataItem::SymRef {
                        width: DataWidth::Long,
                        name: "a".to_string(),
                        offset: -4,
                    },
                    DataItem::SymRef {
                        width: DataWidth::Long,
                        name: "b".to_string(),
                        offset: 16,
                    },
                    DataItem::SymRef {
                        width: DataWidth::Long,
                        name: "c".to_string(),
                        offset: 0,
                    },
                    DataItem::Str("\"hi\"".to_string()),
                    DataItem::Int {
                        width: DataWidth::Byte,
                        val: 0,
                    },
                ],
            })]
        );

        let invalid_cases = [
            ("int_plus_int.ssa", "data $x = { l 1 + 2 }\n", 1usize),
            ("chained_plus.ssa", "data $x = { l $a + 4 + 8 }\n", 1usize),
            ("sym_plus_sym.ssa", "data $x = { l $a + $b }\n", 1usize),
            ("newline_plus.ssa", "data $x = { l $a +\n 4 }\n", 1usize),
            ("sym_plus_tmp.ssa", "data $x = { l $a + %bad }\n", 1usize),
            ("leading_plus.ssa", "data $x = { l + 4 }\n", 1usize),
        ];

        invalid_cases
            .iter()
            .for_each(|&(name, src, expected_line)| {
                let err = parse_module(src, name, &mut interner).unwrap_err();
                match err {
                    CompileError::Parse {
                        filename,
                        line,
                        kind,
                        ..
                    } => {
                        assert_eq!(filename, name);
                        assert_eq!(line, expected_line);
                        assert_eq!(kind, ParseErrorKind::InvalidDataOffset);
                    }
                    other => panic!("expected InvalidDataOffset for {name}, got {other:?}"),
                }
            });
    }

    #[test]
    fn parse_negative_syntax_and_type_fixtures() {
        let dir = workspace_root().join("tests/negative");
        let mut interner = StringInterner::new();

        let parse_cases: &[(&str, usize, ParseErrorKind)] = &[
            (
                "unterminated_str.ssa",
                2,
                ParseErrorKind::UnterminatedString,
            ),
            ("phi_in_start.ssa", 4, ParseErrorKind::PhiInStartBlock),
            ("unexpected_phi.ssa", 11, ParseErrorKind::UnexpectedPhi),
            ("missing_jmp.ssa", 5, ParseErrorKind::MissingJump),
            (
                "type_u64_overflow.ssa",
                2,
                ParseErrorKind::TypeSizeOverflow {
                    type_name: "huge".to_string(),
                },
            ),
            (
                "invalid_data_offset.ssa",
                3,
                ParseErrorKind::InvalidDataOffset,
            ),
            (
                "non_byte_string_data.ssa",
                2,
                ParseErrorKind::UnexpectedToken {
                    expected: "numeric or symbol data item".to_string(),
                    found: "string literal".to_string(),
                },
            ),
            ("invalid_blit_size.ssa", 4, ParseErrorKind::InvalidBlitSize),
            ("invalid_dbgloc.ssa", 4, ParseErrorKind::InvalidDbgloc),
            ("ret_in_void.ssa", 4, ParseErrorKind::ReturnInVoidFunction),
        ];

        parse_cases
            .iter()
            .for_each(|(file, expected_line, expected_kind)| {
                let path = dir.join(file);
                let src = fs::read_to_string(&path)
                    .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
                let err = parse_module(&src, file, &mut interner).unwrap_err();
                match err {
                    CompileError::Parse {
                        filename,
                        line,
                        kind,
                        ..
                    } => {
                        assert_eq!(filename, *file);
                        assert_eq!(line, *expected_line);
                        assert_eq!(kind, *expected_kind);
                    }
                    other => panic!("expected Parse error for {file}, got {other:?}"),
                }
            });

        let type_cases: &[(&str, usize, &str)] = &[
            (
                "type_cls_conflict.ssa",
                9,
                "temporary %x is assigned with multiple types",
            ),
            (
                "phi_missing_pred.ssa",
                10,
                "predecessors not matched in phi %x",
            ),
            ("undef_label.ssa", 4, "block @missing is used undefined"),
        ];

        type_cases
            .iter()
            .for_each(|&(file, expected_line, expected_msg)| {
                let path = dir.join(file);
                let src = fs::read_to_string(&path)
                    .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
                let err = parse_module(&src, file, &mut interner).unwrap_err();
                match err {
                    CompileError::Type {
                        filename,
                        line,
                        message,
                    } => {
                        assert_eq!(filename, file);
                        assert_eq!(line, expected_line);
                        assert_eq!(message, expected_msg);
                    }
                    other => panic!("expected Type error for {file}, got {other:?}"),
                }
            });
    }

    #[test]
    fn parse_phi_over_63_preds_ledger_7() {
        let pred_count = 70usize;
        let dispatch_blocks: String = (0..pred_count)
            .map(|i| {
                let cur_lbl = if i == 0 {
                    "start".to_string()
                } else {
                    format!("d{i}")
                };
                if i + 1 == pred_count {
                    format!("@{cur_lbl}\n\tjmp @p{i}\n")
                } else {
                    let next_d = i + 1;
                    format!("@{cur_lbl}\n\t%c{i} =w ceqw %k, {i}\n\tjnz %c{i}, @p{i}, @d{next_d}\n")
                }
            })
            .collect();

        let pred_blocks: String = (0..pred_count)
            .map(|i| format!("@p{i}\n\tjmp @merge\n"))
            .collect();

        let phi_arms = (0..pred_count).map(|i| format!("@p{i} {i}")).join(", ");

        let src = format!(
            "export function w $many_preds(w %k) {{\n{dispatch_blocks}{pred_blocks}@merge\n\t%res =w phi {phi_arms}\n\tret %res\n}}\n"
        );

        let mut interner = StringInterner::new();
        let module = parse_module(&src, "phi_70.ssa", &mut interner)
            .expect("70-predecessor phi must parse and typecheck cleanly");
        assert_eq!(module.items.len(), 1);
        match &module.items[0] {
            ModuleItem::Func(fn_) => {
                let merge_blk = fn_
                    .blks
                    .iter()
                    .find(|b| b.name == "merge")
                    .expect("merge block present");
                assert_eq!(merge_blk.phis.len(), 1);
                let phi = &merge_blk.phis[0];
                assert_eq!(phi.cls, ValCls::Kw);
                let actual_arms: Vec<(String, Option<i64>)> = phi
                    .args
                    .iter()
                    .map(|&(bid, r)| (fn_.blks[bid].name.clone(), fn_.is_con_bits(r)))
                    .collect();
                let expected_arms: Vec<(String, Option<i64>)> = (0..pred_count)
                    .map(|i| (format!("p{i}"), Some(i as i64)))
                    .collect();
                assert_eq!(actual_arms, expected_arms);
            }
            other => panic!("expected Func, got {other:?}"),
        }
    }

    #[test]
    fn parse_desugar_and_typecheck_edge_cases() {
        let mut interner = StringInterner::new();

        let ok_src = concat!(
            "function w $edge(l %x) {\n",
            "@start\n",
            "\t%a =w add %x, 1\n",
            "@next\n",
            "\tcall $callee(w %a, ..., l %x,)\n",
            "\tret\n",
            "}\n",
        );
        let ok_mod = parse_module(ok_src, "edge.ssa", &mut interner).expect("edge parses");
        match &ok_mod.items[0] {
            ModuleItem::Func(fn_) => {
                assert!(!fn_.leaf);
                assert_eq!(fn_.blks.len(), 2);
                assert_eq!(fn_.blks[BlkId(0)].jmp.kind, JmpKind::Jmp);
                assert_eq!(fn_.blks[BlkId(0)].s1, Some(BlkId(1)));
                assert_eq!(fn_.blks[BlkId(1)].jmp.kind, JmpKind::Ret0);
                assert_eq!(fn_.blks[BlkId(1)].jmp.arg, Ref::None);
                let ops: Vec<Op> = fn_.blks[BlkId(1)].ins.iter().map(|i| i.op).collect();
                assert_eq!(ops, vec![Op::Arg, Op::Argv, Op::Arg, Op::Call]);
            }
            other => panic!("expected Func, got {other:?}"),
        }

        let err_cases: &[(&str, &str, ParseErrorKind)] = &[
            (
                "dup_lbl.ssa",
                "function $f() {\n@a\n\tret\n@a\n\tret\n}\n",
                ParseErrorKind::DuplicateLabel("a".to_string()),
            ),
            (
                "jmp_start.ssa",
                "function $f() {\n@start\n\tjmp @start\n}\n",
                ParseErrorKind::JumpToStartBlock,
            ),
            (
                "empty_fn.ssa",
                "function $f() {\n}\n",
                ParseErrorKind::EmptyFunction,
            ),
            (
                "arity_add.ssa",
                "function w $f() {\n@start\n\t%x =w add 1, 2, 3\n\tret %x\n}\n",
                ParseErrorKind::InvalidArity {
                    op: "add",
                    expected: "0..=2",
                    found: 3,
                },
            ),
            (
                "arity_blit.ssa",
                "function $f(l %a, l %b) {\n@start\n\tblit %a, %b\n\tret\n}\n",
                ParseErrorKind::InvalidArity {
                    op: "blit",
                    expected: "3",
                    found: 2,
                },
            ),
            (
                "vastart_nonvararg.ssa",
                "function $f(l %ap) {\n@start\n\tvastart %ap\n\tret\n}\n",
                ParseErrorKind::Other("cannot use vastart in non-variadic function".to_string()),
            ),
        ];

        err_cases.iter().for_each(|(name, src, expected_kind)| {
            let err = parse_module(src, name, &mut interner).unwrap_err();
            match err {
                CompileError::Parse { kind, .. } => assert_eq!(kind, *expected_kind),
                other => panic!("expected Parse error for {name}, got {other:?}"),
            }
        });

        let kw_to_kl_err = parse_module(
            "function l $bad(w %x) {\n@start\n\tret %x\n}\n",
            "kw_to_kl.ssa",
            &mut interner,
        )
        .unwrap_err();
        match kw_to_kl_err {
            CompileError::Type {
                filename,
                line,
                message,
            } => {
                assert_eq!(filename, "kw_to_kl.ssa");
                assert_eq!(line, 3);
                assert_eq!(message, "invalid type for jump argument %x in block @start");
            }
            other => panic!("expected Type error, got {other:?}"),
        }
    }

    #[test]
    fn parse_rejects_void_only_opcodes_in_assignment() {
        let mut interner = StringInterner::new();
        let cases = [
            (
                "assign_dbgloc.ssa",
                "function w $f() {\n@start\n\t%x =w dbgloc 1, 2\n\tret %x\n}\n",
                "keyword 'Op(Dbgloc)'",
            ),
            (
                "assign_storew.ssa",
                "function w $f(l %p) {\n@start\n\t%x =w storew 1, %p\n\tret %x\n}\n",
                "keyword 'Op(Storew)'",
            ),
            (
                "assign_vastart.ssa",
                "function w $f(l %ap, ...) {\n@start\n\t%x =w vastart %ap\n\tret %x\n}\n",
                "keyword 'Op(Vastart)'",
            ),
        ];

        cases.iter().for_each(|&(name, src, expected_found)| {
            match parse_module(src, name, &mut interner) {
                Err(CompileError::Parse {
                    filename,
                    line,
                    kind,
                    ..
                }) => {
                    assert_eq!(filename, name);
                    assert_eq!(line, 3);
                    assert_eq!(
                        kind,
                        ParseErrorKind::UnexpectedToken {
                            expected: "keyword 'Call' or keyword 'Phi' or token".to_string(),
                            found: expected_found.to_string(),
                        }
                    );
                }
                other => panic!("expected Parse UnexpectedToken for {name}, got {other:?}"),
            }
        });
    }

    #[test]
    fn parse_rejects_negative_zero_fill_count() {
        let mut interner = StringInterner::new();
        let err =
            parse_module("data $neg = { z -5 }\n", "neg_zero.ssa", &mut interner).unwrap_err();
        match err {
            CompileError::Parse {
                filename,
                line,
                kind,
                ..
            } => {
                assert_eq!(filename, "neg_zero.ssa");
                assert_eq!(line, 1);
                assert_eq!(
                    kind,
                    ParseErrorKind::Other("negative zero-fill count".to_string())
                );
            }
            other => panic!("expected Parse error for negative zero-fill count, got {other:?}"),
        }
    }

    #[test]
    fn parse_rejects_string_zero_fill_count() {
        let mut interner = StringInterner::new();
        let err =
            parse_module("data $s = { z \"abc\" }\n", "str_zero.ssa", &mut interner).unwrap_err();
        match err {
            CompileError::Parse {
                filename,
                line,
                kind,
                ..
            } => {
                assert_eq!(filename, "str_zero.ssa");
                assert_eq!(line, 1);
                assert_eq!(
                    kind,
                    ParseErrorKind::UnexpectedToken {
                        expected: "integer zero-fill count".to_string(),
                        found: "string literal".to_string(),
                    }
                );
            }
            other => panic!("expected Parse error for string zero-fill count, got {other:?}"),
        }
    }

    #[test]
    fn parse_dec05_constant_pool_separation() {
        let mut interner = StringInterner::new();
        let src = concat!(
            "function w $dec05() {\n",
            "@start\n",
            "\t%a =l copy 3735936685\n",
            "\t%b =w copy 0\n",
            "\t%c =s copy s_0.0\n",
            "\t%d =d copy d_0.0\n",
            "\t%e =w copy 1065353216\n",
            "\t%f =s copy s_1.0\n",
            "\tret %b\n",
            "}\n",
        );
        let module = parse_module(src, "dec05.ssa", &mut interner).expect("dec05 module parses");
        match &module.items[0] {
            ModuleItem::Func(fn_) => {
                let cids: Vec<ConId> = fn_.blks[fn_.start]
                    .ins
                    .iter()
                    .map(|ins| ins.arg[0].as_con().expect("constant operand"))
                    .collect();
                assert_eq!(cids.len(), 6);
                let [cid_dead, cid_zero, cid_s0, cid_d0, cid_bits1, cid_s1] =
                    <[ConId; 6]>::try_from(cids).expect("six constant operands");

                assert_ne!(cid_dead, ConId(0));
                assert_eq!(cid_zero, ConId(1));
                assert_ne!(cid_s0, ConId(1));
                assert_ne!(cid_d0, ConId(1));
                assert_ne!(cid_d0, cid_s0);
                assert_ne!(cid_bits1, cid_s1);

                assert_eq!(fn_.cons[ConId(0)], Con::int(0xdead_dead));
                assert_eq!(fn_.cons[cid_dead], Con::int(3735936685));
                assert_eq!(fn_.cons[cid_zero], Con::int(0));
                assert_eq!(fn_.cons[cid_s0], Con::single(0.0));
                assert_eq!(fn_.cons[cid_d0], Con::double(0.0));
                assert_eq!(fn_.cons[cid_bits1], Con::int(1065353216));
                assert_eq!(fn_.cons[cid_s1], Con::single(1.0));
            }
            other => panic!("expected Func, got {other:?}"),
        }
    }
}
