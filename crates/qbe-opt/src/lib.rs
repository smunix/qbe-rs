//! Target-independent middle-end and target-parameterized backend core passes.

pub mod abi;
pub mod cfg;
pub mod promote;
pub mod ssa;

pub use abi::elimsb;
pub use cfg::{
    dom, fillcfg, filldom, fillfron, fillloop, ifgraph, lca, loopiter, reaches, reaches_not_via,
    sdom, simplcfg, simpljmp,
};
pub use promote::promote;
pub use ssa::{filluse, phicls, ssa, ssacheck};

#[cfg(test)]
mod cfg_promote_ssa {
    use std::io::Write;

    use qbe_ir::{
        Blk, BlkId, Cls, CompileError, ConId, DebugCtx, DebugFlags, Fn, Idx, Ins, Jmp, JmpKind,
        Lnk, LoopInfo, Op, Phi, Ref, RegInfo, SecondaryMap, StringInterner, TargetKind, TargetSpec,
        TmpId, ValCls, Width, print_fn,
    };

    use crate::ssa::compute_live_for_ssa;
    use crate::{
        dom, elimsb, fillcfg, filldom, fillfron, fillloop, filluse, ifgraph, lca, phicls, promote,
        reaches, reaches_not_via, sdom, simplcfg, simpljmp, ssa, ssacheck,
    };

    struct MockTarget;

    impl TargetSpec for MockTarget {
        fn kind(&self) -> TargetKind {
            TargetKind::Arm64
        }

        fn name(&self) -> &'static str {
            "mock"
        }

        fn reg_info(&self) -> RegInfo {
            static RSAVE: [u8; 4] = [0, 1, 8, 9];
            RegInfo {
                gpr0: 0,
                ngpr: 8,
                fpr0: 8,
                nfpr: 8,
                rglob: (1u64 << 6) | (1u64 << 7),
                nrglob: 2,
                rsave: &RSAVE,
                nrsave: [2, 2],
            }
        }

        fn ret_regs(&self, call_ref: Ref) -> (u64, [u8; 2]) {
            match call_ref.as_call().unwrap_or(0) {
                0 => (0, [0, 0]),
                1 => (1u64 << 0, [1, 0]),
                2 => (1u64 << 8, [0, 1]),
                _ => ((1u64 << 0) | (1u64 << 8), [1, 1]),
            }
        }

        fn arg_regs(&self, call_ref: Ref) -> (u64, [u8; 2]) {
            let v = call_ref.as_call().unwrap_or(0);
            let nint = ((v >> 4) & 3) as u8;
            let nfp = ((v >> 6) & 3) as u8;
            let mask = (0..nint).fold(0u64, |acc, i| acc | (1u64 << i))
                | (0..nfp).fold(0u64, |acc, i| acc | (1u64 << (8 + i)));
            (mask, [nint, nfp])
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

    struct ZeroRglobTarget;

    impl TargetSpec for ZeroRglobTarget {
        fn kind(&self) -> TargetKind {
            TargetKind::Arm64
        }

        fn name(&self) -> &'static str {
            "zero-rglob"
        }

        fn reg_info(&self) -> RegInfo {
            static RSAVE: [u8; 4] = [0, 1, 8, 9];
            RegInfo {
                gpr0: 0,
                ngpr: 8,
                fpr0: 8,
                nfpr: 8,
                rglob: 0,
                nrglob: 0,
                rsave: &RSAVE,
                nrsave: [2, 2],
            }
        }

        fn ret_regs(&self, call_ref: Ref) -> (u64, [u8; 2]) {
            MockTarget.ret_regs(call_ref)
        }

        fn arg_regs(&self, call_ref: Ref) -> (u64, [u8; 2]) {
            MockTarget.arg_regs(call_ref)
        }

        fn mem_args(&self, op: Op) -> u8 {
            MockTarget.mem_args(op)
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

    fn make_fn(name: &str) -> Fn {
        let mut fn_ = Fn::new(name, Lnk::default());
        fn_.bind_target_regs(MockTarget.reg_info());
        fn_
    }

    fn add_named_tmp(fn_: &mut Fn, name: &str, cls: Cls) -> TmpId {
        let tid = fn_.new_tmp(None, cls);
        fn_.tmps[tid].name = name.to_owned();
        tid
    }

    #[test]
    fn fillcfg_rpo_unreachable_pruning_phi_cleanup_and_hot_fallthrough() {
        let mut fn_ = make_fn("cfg_test");
        let b_start = fn_.blks.push(Blk::new("start"));
        let b_hot = fn_.blks.push(Blk::new("hot"));
        let b_cold = fn_.blks.push(Blk::new("cold"));
        let b_dead = fn_.blks.push(Blk::new("dead"));
        let b_join = fn_.blks.push(Blk::new("join"));
        fn_.start = b_start;

        let cond = add_named_tmp(&mut fn_, "cond", Cls::Kw);
        let merged = add_named_tmp(&mut fn_, "merged", Cls::Kw);
        let c1 = Ref::Con(fn_.get_con(1));
        let c2 = Ref::Con(fn_.get_con(2));
        let c3 = Ref::Con(fn_.get_con(3));
        let c4 = Ref::Con(fn_.get_con(4));

        fn_.blks[b_start].ins.push(Ins::new(
            Op::Par,
            ValCls::Kw,
            Ref::Tmp(cond),
            Ref::None,
            Ref::None,
        ));
        fn_.blks[b_start].jmp = Jmp::new(JmpKind::Jnz, Ref::Tmp(cond));
        fn_.blks[b_start].s1 = Some(b_hot);
        fn_.blks[b_start].s2 = Some(b_cold);

        fn_.blks[b_hot].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        fn_.blks[b_hot].s1 = Some(b_join);

        fn_.blks[b_cold].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        fn_.blks[b_cold].s1 = Some(b_join);

        fn_.blks[b_dead].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        fn_.blks[b_dead].s1 = Some(b_join);

        fn_.blks[b_join].phis.push(Phi {
            to: Ref::Tmp(merged),
            cls: ValCls::Kw,
            args: vec![(b_hot, c1), (b_dead, c2), (b_start, c3), (b_cold, c4)],
        });
        fn_.blks[b_join].jmp = Jmp::new(JmpKind::Retw, Ref::Tmp(merged));

        let cfg = fillcfg(&mut fn_, None);
        assert_eq!(fn_.rpo, vec![b_start, b_cold, b_hot, b_join]);
        assert_eq!(fn_.blks[b_start].rpo_id, Some(0));
        assert_eq!(fn_.blks[b_cold].rpo_id, Some(1));
        assert_eq!(fn_.blks[b_hot].rpo_id, Some(2));
        assert_eq!(fn_.blks[b_join].rpo_id, Some(3));
        assert_eq!(fn_.blks[b_dead].rpo_id, None);
        assert_eq!(cfg.preds[b_start], vec![]);
        assert_eq!(cfg.preds[b_cold], vec![b_start]);
        assert_eq!(cfg.preds[b_hot], vec![b_start]);
        assert_eq!(cfg.preds[b_join], vec![b_cold, b_hot]);
        assert_eq!(cfg.preds[b_dead], vec![]);
        assert_eq!(
            fn_.blks[b_join].phis[0].args,
            vec![(b_hot, c1), (b_cold, c4)]
        );

        let mut loops = LoopInfo {
            weight: SecondaryMap::with_len(fn_.blks.len(), 1),
        };
        loops.weight[b_hot] = 10;
        loops.weight[b_cold] = 1;
        let cfg_hot = fillcfg(&mut fn_, Some(&loops));
        assert_eq!(fn_.rpo, vec![b_start, b_hot, b_cold, b_join]);
        assert_eq!(fn_.blks[b_hot].rpo_id, Some(1));
        assert_eq!(fn_.blks[b_cold].rpo_id, Some(2));
        assert_eq!(cfg_hot.preds[b_join], vec![b_hot, b_cold]);
    }

    #[test]
    fn filldom_fillfron_and_fillloop_on_diamond_and_nested_loops() {
        let mut fn_ = make_fn("dom_loop");
        let b_start = fn_.blks.push(Blk::new("start"));
        let b_ohdr = fn_.blks.push(Blk::new("outer_hdr"));
        let b_ihdr = fn_.blks.push(Blk::new("inner_hdr"));
        let b_ibody = fn_.blks.push(Blk::new("inner_body"));
        let b_olatch = fn_.blks.push(Blk::new("outer_latch"));
        let b_dleft = fn_.blks.push(Blk::new("dleft"));
        let b_dright = fn_.blks.push(Blk::new("dright"));
        let b_exit = fn_.blks.push(Blk::new("exit"));
        let b_dead = fn_.blks.push(Blk::new("dead"));
        fn_.start = b_start;

        let cond = add_named_tmp(&mut fn_, "c", Cls::Kw);
        fn_.blks[b_start].ins.push(Ins::new(
            Op::Par,
            ValCls::Kw,
            Ref::Tmp(cond),
            Ref::None,
            Ref::None,
        ));
        fn_.blks[b_start].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        fn_.blks[b_start].s1 = Some(b_ohdr);

        fn_.blks[b_ohdr].jmp = Jmp::new(JmpKind::Jnz, Ref::Tmp(cond));
        fn_.blks[b_ohdr].s1 = Some(b_ihdr);
        fn_.blks[b_ohdr].s2 = Some(b_dleft);

        fn_.blks[b_ihdr].jmp = Jmp::new(JmpKind::Jnz, Ref::Tmp(cond));
        fn_.blks[b_ihdr].s1 = Some(b_ibody);
        fn_.blks[b_ihdr].s2 = Some(b_olatch);

        fn_.blks[b_ibody].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        fn_.blks[b_ibody].s1 = Some(b_ihdr);

        fn_.blks[b_olatch].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        fn_.blks[b_olatch].s1 = Some(b_ohdr);

        fn_.blks[b_dleft].jmp = Jmp::new(JmpKind::Jnz, Ref::Tmp(cond));
        fn_.blks[b_dleft].s1 = Some(b_dright);
        fn_.blks[b_dleft].s2 = Some(b_exit);

        fn_.blks[b_dright].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        fn_.blks[b_dright].s1 = Some(b_exit);

        fn_.blks[b_exit].jmp = Jmp::new(JmpKind::Ret0, Ref::None);
        fn_.blks[b_dead].jmp = Jmp::new(JmpKind::Ret0, Ref::None);

        let cfg = fillcfg(&mut fn_, None);
        let mut dom_info = filldom(&fn_, &cfg);

        assert_eq!(dom_info.idom[b_start], None);
        assert_eq!(dom_info.idom[b_ohdr], Some(b_start));
        assert_eq!(dom_info.idom[b_ihdr], Some(b_ohdr));
        assert_eq!(dom_info.idom[b_ibody], Some(b_ihdr));
        assert_eq!(dom_info.idom[b_olatch], Some(b_ihdr));
        assert_eq!(dom_info.idom[b_dleft], Some(b_ohdr));
        assert_eq!(dom_info.idom[b_dright], Some(b_dleft));
        assert_eq!(dom_info.idom[b_exit], Some(b_dleft));
        assert_eq!(dom_info.idom[b_dead], None);

        assert_eq!(dom_info.depth[b_start], 0);
        assert_eq!(dom_info.depth[b_ohdr], 1);
        assert_eq!(dom_info.depth[b_ihdr], 2);
        assert_eq!(dom_info.depth[b_ibody], 3);
        assert_eq!(dom_info.depth[b_olatch], 3);
        assert_eq!(dom_info.depth[b_dleft], 2);
        assert_eq!(dom_info.depth[b_dright], 3);
        assert_eq!(dom_info.depth[b_exit], 3);

        assert!(sdom(b_start, b_ibody, &fn_, &dom_info));
        assert!(!sdom(b_ibody, b_ibody, &fn_, &dom_info));
        assert!(dom(b_ibody, b_ibody, &fn_, &dom_info));
        assert!(!dom(b_ihdr, b_dleft, &fn_, &dom_info));
        assert_eq!(lca(Some(b_ibody), Some(b_dright), &dom_info), Some(b_ohdr));
        assert_eq!(lca(Some(b_ibody), Some(b_olatch), &dom_info), Some(b_ihdr));
        assert_eq!(lca(None, Some(b_exit), &dom_info), Some(b_exit));

        fillfron(&fn_, &cfg, &mut dom_info);
        assert_eq!(dom_info.fron[b_start], vec![]);
        assert_eq!(dom_info.fron[b_ohdr], vec![b_ohdr]);
        assert_eq!(dom_info.fron[b_ihdr], vec![b_ohdr, b_ihdr]);
        assert_eq!(dom_info.fron[b_ibody], vec![b_ihdr]);
        assert_eq!(dom_info.fron[b_olatch], vec![b_ohdr]);
        assert_eq!(dom_info.fron[b_dleft], vec![]);
        assert_eq!(dom_info.fron[b_dright], vec![b_exit]);
        assert_eq!(dom_info.fron[b_exit], vec![]);

        let loops = fillloop(&fn_, &cfg);
        assert_eq!(loops.weight[b_start], 1);
        assert_eq!(loops.weight[b_ohdr], 10);
        assert_eq!(loops.weight[b_ihdr], 100);
        assert_eq!(loops.weight[b_ibody], 100);
        assert_eq!(loops.weight[b_olatch], 10);
        assert_eq!(loops.weight[b_dleft], 1);
        assert_eq!(loops.weight[b_dright], 1);
        assert_eq!(loops.weight[b_exit], 1);
        assert_eq!(loops.weight[b_dead], 0);
    }

    #[test]
    fn simplcfg_merges_single_pred_blocks_collapses_empty_jnz_and_emits_debug_c() {
        let mut fn_ = make_fn("simpl_cfg");
        let b_start = fn_.blks.push(Blk::new("start"));
        let b_mid = fn_.blks.push(Blk::new("mid"));
        let b_t = fn_.blks.push(Blk::new("then_empty"));
        let b_f = fn_.blks.push(Blk::new("else_empty"));
        let b_end = fn_.blks.push(Blk::new("end"));
        fn_.start = b_start;

        let p = add_named_tmp(&mut fn_, "p", Cls::Kw);
        let q = add_named_tmp(&mut fn_, "q", Cls::Kw);
        let r = add_named_tmp(&mut fn_, "r", Cls::Kw);
        let c1 = Ref::Con(fn_.get_con(1));

        fn_.blks[b_start].ins.push(Ins::new(
            Op::Par,
            ValCls::Kw,
            Ref::Tmp(p),
            Ref::None,
            Ref::None,
        ));
        fn_.blks[b_start].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        fn_.blks[b_start].s1 = Some(b_mid);

        fn_.blks[b_mid].phis.push(Phi {
            to: Ref::Tmp(q),
            cls: ValCls::Kw,
            args: vec![(b_start, Ref::Tmp(p))],
        });
        fn_.blks[b_mid].ins.push(Ins::nop());
        fn_.blks[b_mid]
            .ins
            .push(Ins::new(Op::Add, ValCls::Kw, Ref::Tmp(r), Ref::Tmp(q), c1));
        fn_.blks[b_mid].jmp = Jmp::new(JmpKind::Jnz, Ref::Tmp(r));
        fn_.blks[b_mid].s1 = Some(b_t);
        fn_.blks[b_mid].s2 = Some(b_f);

        fn_.blks[b_t].ins.push(Ins::nop());
        fn_.blks[b_t].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        fn_.blks[b_t].s1 = Some(b_end);

        fn_.blks[b_f].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        fn_.blks[b_f].s1 = Some(b_end);

        fn_.blks[b_end].jmp = Jmp::new(JmpKind::Retw, Ref::Tmp(r));

        let mut cfg = fillcfg(&mut fn_, None);
        let interner = StringInterner::new();
        let mut expected_before = Vec::new();
        writeln!(&mut expected_before, "\n> Before CFG simplification:").unwrap();
        print_fn(&fn_, &interner, &mut expected_before).unwrap();

        let mut dbg_buf = Vec::new();
        {
            let mut dbg = DebugCtx {
                flags: DebugFlags::C,
                interner: &interner,
                out: &mut dbg_buf,
            };
            simplcfg(&mut fn_, &mut cfg, Some(&mut dbg));
        }

        assert_eq!(fn_.rpo, vec![b_start, b_end]);
        assert_eq!(cfg.preds[b_start], vec![]);
        assert_eq!(cfg.preds[b_end], vec![b_start]);
        assert_eq!(fn_.blks[b_start].phis, vec![]);
        assert_eq!(
            fn_.blks[b_start].ins,
            vec![
                Ins::new(Op::Par, ValCls::Kw, Ref::Tmp(p), Ref::None, Ref::None),
                Ins::new(Op::Copy, ValCls::Kw, Ref::Tmp(q), Ref::Tmp(p), Ref::None),
                Ins::new(Op::Add, ValCls::Kw, Ref::Tmp(r), Ref::Tmp(q), c1),
            ]
        );
        assert_eq!(fn_.blks[b_start].jmp, Jmp::new(JmpKind::Jmp, Ref::None));
        assert_eq!(fn_.blks[b_start].s1, Some(b_end));
        assert_eq!(fn_.blks[b_start].s2, None);
        assert_eq!(fn_.blks[b_end].jmp, Jmp::new(JmpKind::Retw, Ref::Tmp(r)));

        let mut expected_dbg = expected_before;
        writeln!(&mut expected_dbg, "\n> After CFG simplification:").unwrap();
        print_fn(&fn_, &interner, &mut expected_dbg).unwrap();
        assert_eq!(
            String::from_utf8(dbg_buf).unwrap(),
            String::from_utf8(expected_dbg).unwrap()
        );

        simplcfg(&mut fn_, &mut cfg, None);
        assert_eq!(fn_.rpo, vec![b_start]);
        assert_eq!(fn_.blks[b_start].jmp, Jmp::new(JmpKind::Retw, Ref::Tmp(r)));
        assert_eq!(fn_.blks[b_start].s1, None);
    }

    #[test]
    fn simpljmp_shared_ret_block_and_trampoline_folding() {
        let mut fn_ = make_fn("simpl_jmp");
        let b_start = fn_.blks.push(Blk::new("start"));
        let b_t1 = fn_.blks.push(Blk::new("tramp1"));
        let b_t2 = fn_.blks.push(Blk::new("tramp2"));
        let b_ret1 = fn_.blks.push(Blk::new("ret1"));
        let b_ret2 = fn_.blks.push(Blk::new("ret2"));
        fn_.start = b_start;

        let cond = add_named_tmp(&mut fn_, "c", Cls::Kw);
        fn_.blks[b_start].ins.push(Ins::new(
            Op::Par,
            ValCls::Kw,
            Ref::Tmp(cond),
            Ref::None,
            Ref::None,
        ));
        fn_.blks[b_start].jmp = Jmp::new(JmpKind::Jnz, Ref::Tmp(cond));
        fn_.blks[b_start].s1 = Some(b_t1);
        fn_.blks[b_start].s2 = Some(b_ret2);

        fn_.blks[b_t1].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        fn_.blks[b_t1].s1 = Some(b_t2);

        fn_.blks[b_t2].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        fn_.blks[b_t2].s1 = Some(b_ret1);

        fn_.blks[b_ret1].jmp = Jmp::new(JmpKind::Ret0, Ref::None);
        fn_.blks[b_ret2].jmp = Jmp::new(JmpKind::Ret0, Ref::None);

        let cfg = fillcfg(&mut fn_, None);
        let mut loops = fillloop(&fn_, &cfg);
        let expected_ret_id = BlkId(fn_.blks.len() as u32);

        simpljmp(&mut fn_, &cfg, &mut loops);
        let final_cfg = fillcfg(&mut fn_, Some(&loops));

        assert_eq!(fn_.rpo, vec![b_start, expected_ret_id]);
        assert_eq!(fn_.blks[b_start].jmp, Jmp::new(JmpKind::Jmp, Ref::None));
        assert_eq!(fn_.blks[b_start].s1, Some(expected_ret_id));
        assert_eq!(fn_.blks[b_start].s2, None);
        assert_eq!(
            fn_.blks[expected_ret_id].jmp,
            Jmp::new(JmpKind::Ret0, Ref::None)
        );
        assert_eq!(loops.weight[expected_ret_id], 0);
        assert_eq!(final_cfg.preds[expected_ret_id], vec![b_start]);
    }

    #[test]
    fn elimsb_rewrites_all_subword_par_arg_and_ret_variants() {
        let mut fn_ = make_fn("elimsb_test");
        let b0 = fn_.blks.push(Blk::new("b0"));
        let b1 = fn_.blks.push(Blk::new("b1"));
        let b2 = fn_.blks.push(Blk::new("b2"));
        let b3 = fn_.blks.push(Blk::new("b3"));
        let b4 = fn_.blks.push(Blk::new("b4"));
        fn_.start = b0;

        let t0 = Ref::Tmp(add_named_tmp(&mut fn_, "t0", Cls::Kw));
        let t1 = Ref::Tmp(add_named_tmp(&mut fn_, "t1", Cls::Kw));
        let t2 = Ref::Tmp(add_named_tmp(&mut fn_, "t2", Cls::Kw));
        let t3 = Ref::Tmp(add_named_tmp(&mut fn_, "t3", Cls::Kw));
        let t4 = Ref::Tmp(add_named_tmp(&mut fn_, "t4", Cls::Kl));

        fn_.blks[b0].ins = vec![
            Ins::new(Op::Parsb, ValCls::Kw, t0, Ref::None, Ref::None),
            Ins::new(Op::Parub, ValCls::Kw, t1, Ref::None, Ref::None),
            Ins::new(Op::Parsh, ValCls::Kw, t2, Ref::None, Ref::None),
            Ins::new(Op::Paruh, ValCls::Kw, t3, Ref::None, Ref::None),
            Ins::new(Op::Parc, ValCls::Kl, t4, Ref::None, Ref::None),
            Ins::new(Op::Argsb, ValCls::Kw, Ref::None, t0, Ref::None),
            Ins::new(Op::Argub, ValCls::Kw, Ref::None, t1, Ref::None),
            Ins::new(Op::Argsh, ValCls::Kw, Ref::None, t2, Ref::None),
            Ins::new(Op::Arguh, ValCls::Kw, Ref::None, t3, Ref::None),
            Ins::new(Op::Argc, ValCls::Kl, Ref::None, t4, Ref::None),
        ];
        fn_.blks[b0].jmp = Jmp::new(JmpKind::Retsb, t0);
        fn_.blks[b1].jmp = Jmp::new(JmpKind::Retub, t1);
        fn_.blks[b2].jmp = Jmp::new(JmpKind::Retsh, t2);
        fn_.blks[b3].jmp = Jmp::new(JmpKind::Retuh, t3);
        fn_.blks[b4].jmp = Jmp::new(JmpKind::Retl, t4);

        elimsb(&mut fn_);

        let ops: Vec<Op> = fn_.blks[b0].ins.iter().map(|i| i.op).collect();
        assert_eq!(
            ops,
            vec![
                Op::Par,
                Op::Par,
                Op::Par,
                Op::Par,
                Op::Parc,
                Op::Arg,
                Op::Arg,
                Op::Arg,
                Op::Arg,
                Op::Argc,
            ]
        );
        assert_eq!(fn_.blks[b0].jmp.kind, JmpKind::Retw);
        assert_eq!(fn_.blks[b1].jmp.kind, JmpKind::Retw);
        assert_eq!(fn_.blks[b2].jmp.kind, JmpKind::Retw);
        assert_eq!(fn_.blks[b3].jmp.kind, JmpKind::Retw);
        assert_eq!(fn_.blks[b4].jmp.kind, JmpKind::Retl);
    }

    #[test]
    fn promote_uniform_slots_and_rejects_read_never_stored() {
        let mut fn_ = make_fn("promote_ok");
        let b_start = fn_.blks.push(Blk::new("start"));
        let b_next = fn_.blks.push(Blk::new("next"));
        fn_.start = b_start;

        let slot_w = add_named_tmp(&mut fn_, "sw", Cls::Kl);
        let slot_b = add_named_tmp(&mut fn_, "sb", Cls::Kl);
        let slot_esc = add_named_tmp(&mut fn_, "sesc", Cls::Kl);
        let slot_dead = add_named_tmp(&mut fn_, "sdead", Cls::Kl);
        let slot_dyn = add_named_tmp(&mut fn_, "sdyn", Cls::Kl);
        let sink = add_named_tmp(&mut fn_, "sink", Cls::Kl);
        let lw = add_named_tmp(&mut fn_, "lw", Cls::Kw);
        let lwl = add_named_tmp(&mut fn_, "lwl", Cls::Kl);
        let ls = add_named_tmp(&mut fn_, "ls", Cls::Ks);
        let lb = add_named_tmp(&mut fn_, "lb", Cls::Kw);
        let ldyn = add_named_tmp(&mut fn_, "ldyn", Cls::Kw);

        let c4 = Ref::Con(fn_.get_con(4));
        let c8 = Ref::Con(fn_.get_con(8));
        let c42 = Ref::Con(fn_.get_con(42));
        let c7 = Ref::Con(fn_.get_con(7));

        fn_.blks[b_start].ins = vec![
            Ins::new(Op::Par, ValCls::Kl, Ref::Tmp(sink), Ref::None, Ref::None),
            Ins::new(Op::Alloc4, ValCls::Kl, Ref::Tmp(slot_w), c4, Ref::None),
            Ins::new(Op::Alloc4, ValCls::Kl, Ref::Tmp(slot_b), c4, Ref::None),
            Ins::new(Op::Alloc8, ValCls::Kl, Ref::Tmp(slot_esc), c8, Ref::None),
            Ins::new(Op::Alloc4, ValCls::Kl, Ref::Tmp(slot_dead), c4, Ref::None),
            Ins::new(Op::Storew, ValCls::Kw, Ref::None, c42, Ref::Tmp(slot_w)),
            Ins::new(Op::Storeb, ValCls::Kw, Ref::None, c7, Ref::Tmp(slot_b)),
            Ins::new(
                Op::Storel,
                ValCls::Kl,
                Ref::None,
                Ref::Tmp(slot_esc),
                Ref::Tmp(sink),
            ),
        ];
        fn_.blks[b_start].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        fn_.blks[b_start].s1 = Some(b_next);

        fn_.blks[b_next].ins = vec![
            Ins::new(Op::Alloc4, ValCls::Kl, Ref::Tmp(slot_dyn), c4, Ref::None),
            Ins::new(Op::Storew, ValCls::Kw, Ref::None, c7, Ref::Tmp(slot_dyn)),
            Ins::new(
                Op::Loadsw,
                ValCls::Kw,
                Ref::Tmp(ldyn),
                Ref::Tmp(slot_dyn),
                Ref::None,
            ),
            Ins::new(
                Op::Loadsw,
                ValCls::Kw,
                Ref::Tmp(lw),
                Ref::Tmp(slot_w),
                Ref::None,
            ),
            Ins::new(
                Op::Loaduw,
                ValCls::Kl,
                Ref::Tmp(lwl),
                Ref::Tmp(slot_w),
                Ref::None,
            ),
            Ins::new(
                Op::Load,
                ValCls::Ks,
                Ref::Tmp(ls),
                Ref::Tmp(slot_w),
                Ref::None,
            ),
            Ins::new(
                Op::Loadsb,
                ValCls::Kw,
                Ref::Tmp(lb),
                Ref::Tmp(slot_b),
                Ref::None,
            ),
        ];
        fn_.blks[b_next].jmp = Jmp::new(JmpKind::Retw, Ref::Tmp(lw));

        let cfg = fillcfg(&mut fn_, None);
        let uses = filluse(&mut fn_, &cfg);
        let interner = StringInterner::new();
        let mut dbg_buf = Vec::new();
        {
            let mut dbg = DebugCtx {
                flags: DebugFlags::M,
                interner: &interner,
                out: &mut dbg_buf,
            };
            promote(&mut fn_, &cfg, &uses, Some(&mut dbg)).unwrap();
        }

        assert_eq!(
            fn_.blks[b_start].ins,
            vec![
                Ins::new(Op::Par, ValCls::Kl, Ref::Tmp(sink), Ref::None, Ref::None),
                Ins::nop(),
                Ins::nop(),
                Ins::new(Op::Alloc8, ValCls::Kl, Ref::Tmp(slot_esc), c8, Ref::None),
                Ins::nop(),
                Ins::new(Op::Copy, ValCls::Kw, Ref::Tmp(slot_w), c42, Ref::None),
                Ins::new(Op::Copy, ValCls::Kw, Ref::Tmp(slot_b), c7, Ref::None),
                Ins::new(
                    Op::Storel,
                    ValCls::Kl,
                    Ref::None,
                    Ref::Tmp(slot_esc),
                    Ref::Tmp(sink),
                ),
            ]
        );
        assert_eq!(
            fn_.blks[b_next].ins,
            vec![
                Ins::new(Op::Alloc4, ValCls::Kl, Ref::Tmp(slot_dyn), c4, Ref::None),
                Ins::new(Op::Storew, ValCls::Kw, Ref::None, c7, Ref::Tmp(slot_dyn)),
                Ins::new(
                    Op::Loadsw,
                    ValCls::Kw,
                    Ref::Tmp(ldyn),
                    Ref::Tmp(slot_dyn),
                    Ref::None,
                ),
                Ins::new(
                    Op::Copy,
                    ValCls::Kw,
                    Ref::Tmp(lw),
                    Ref::Tmp(slot_w),
                    Ref::None,
                ),
                Ins::new(
                    Op::Extuw,
                    ValCls::Kl,
                    Ref::Tmp(lwl),
                    Ref::Tmp(slot_w),
                    Ref::None,
                ),
                Ins::new(
                    Op::Cast,
                    ValCls::Ks,
                    Ref::Tmp(ls),
                    Ref::Tmp(slot_w),
                    Ref::None,
                ),
                Ins::new(
                    Op::Extsb,
                    ValCls::Kw,
                    Ref::Tmp(lb),
                    Ref::Tmp(slot_b),
                    Ref::None,
                ),
            ]
        );

        let mut expected_dbg = Vec::new();
        writeln!(&mut expected_dbg, "\n> After slot promotion:").unwrap();
        print_fn(&fn_, &interner, &mut expected_dbg).unwrap();
        assert_eq!(
            String::from_utf8(dbg_buf).unwrap(),
            String::from_utf8(expected_dbg).unwrap()
        );

        let mut bad = make_fn("promote_err");
        let b0 = bad.blks.push(Blk::new("start"));
        bad.start = b0;
        let unread = add_named_tmp(&mut bad, "unread", Cls::Kl);
        let out = add_named_tmp(&mut bad, "out", Cls::Kw);
        let c4_bad = Ref::Con(bad.get_con(4));
        bad.blks[b0].ins = vec![
            Ins::new(Op::Alloc4, ValCls::Kl, Ref::Tmp(unread), c4_bad, Ref::None),
            Ins::new(
                Op::Loadsw,
                ValCls::Kw,
                Ref::Tmp(out),
                Ref::Tmp(unread),
                Ref::None,
            ),
        ];
        bad.blks[b0].jmp = Jmp::new(JmpKind::Retw, Ref::Tmp(out));

        let bad_cfg = fillcfg(&mut bad, None);
        let bad_uses = filluse(&mut bad, &bad_cfg);
        let err = promote(&mut bad, &bad_cfg, &bad_uses, None).unwrap_err();
        match err {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "promote_err");
                assert_eq!(message, "slot %unread is read but never stored to");
            }
            other => panic!("expected InvalidInput, got {other:?}"),
        }
    }

    #[test]
    fn ssa_constructs_pruned_ssa_and_masks_debug_l() {
        let mut fn_ = make_fn("ssa_loop_diamond");
        let b_start = fn_.blks.push(Blk::new("start"));
        let b_hdr = fn_.blks.push(Blk::new("hdr"));
        let b_then = fn_.blks.push(Blk::new("then"));
        let b_else = fn_.blks.push(Blk::new("else"));
        let b_latch = fn_.blks.push(Blk::new("latch"));
        let b_exit = fn_.blks.push(Blk::new("exit"));
        fn_.start = b_start;

        let cond = add_named_tmp(&mut fn_, "c", Cls::Kw);
        let slot_x = add_named_tmp(&mut fn_, "x", Cls::Kl);
        let slot_dead = add_named_tmp(&mut fn_, "dead_x", Cls::Kl);
        let vx = add_named_tmp(&mut fn_, "vx", Cls::Kw);
        let v_add = add_named_tmp(&mut fn_, "v_add", Cls::Kw);
        let v_res = add_named_tmp(&mut fn_, "v_res", Cls::Kw);

        let c0 = Ref::Con(fn_.get_con(0));
        let c1 = Ref::Con(fn_.get_con(1));
        let c4 = Ref::Con(fn_.get_con(4));
        let c9 = Ref::Con(fn_.get_con(9));

        fn_.blks[b_start].ins = vec![
            Ins::new(Op::Par, ValCls::Kw, Ref::Tmp(cond), Ref::None, Ref::None),
            Ins::new(Op::Alloc4, ValCls::Kl, Ref::Tmp(slot_x), c4, Ref::None),
            Ins::new(Op::Alloc4, ValCls::Kl, Ref::Tmp(slot_dead), c4, Ref::None),
            Ins::new(Op::Storew, ValCls::Kw, Ref::None, c0, Ref::Tmp(slot_x)),
            Ins::new(Op::Storew, ValCls::Kw, Ref::None, c0, Ref::Tmp(slot_dead)),
        ];
        fn_.blks[b_start].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        fn_.blks[b_start].s1 = Some(b_hdr);

        fn_.blks[b_hdr].jmp = Jmp::new(JmpKind::Jnz, Ref::Tmp(cond));
        fn_.blks[b_hdr].s1 = Some(b_then);
        fn_.blks[b_hdr].s2 = Some(b_exit);

        fn_.blks[b_then].ins = vec![
            Ins::new(
                Op::Loadsw,
                ValCls::Kw,
                Ref::Tmp(vx),
                Ref::Tmp(slot_x),
                Ref::None,
            ),
            Ins::new(Op::Add, ValCls::Kw, Ref::Tmp(v_add), Ref::Tmp(vx), c1),
            Ins::new(
                Op::Storew,
                ValCls::Kw,
                Ref::None,
                Ref::Tmp(v_add),
                Ref::Tmp(slot_x),
            ),
            Ins::new(Op::Storew, ValCls::Kw, Ref::None, c9, Ref::Tmp(slot_dead)),
        ];
        fn_.blks[b_then].jmp = Jmp::new(JmpKind::Jnz, Ref::Tmp(cond));
        fn_.blks[b_then].s1 = Some(b_latch);
        fn_.blks[b_then].s2 = Some(b_else);

        fn_.blks[b_else].ins = vec![Ins::new(
            Op::Storew,
            ValCls::Kw,
            Ref::None,
            c9,
            Ref::Tmp(slot_x),
        )];
        fn_.blks[b_else].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        fn_.blks[b_else].s1 = Some(b_latch);

        fn_.blks[b_latch].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        fn_.blks[b_latch].s1 = Some(b_hdr);

        fn_.blks[b_exit].ins = vec![Ins::new(
            Op::Loadsw,
            ValCls::Kw,
            Ref::Tmp(v_res),
            Ref::Tmp(slot_x),
            Ref::None,
        )];
        fn_.blks[b_exit].jmp = Jmp::new(JmpKind::Retw, Ref::Tmp(v_res));

        let cfg = fillcfg(&mut fn_, None);
        let uses_pre = filluse(&mut fn_, &cfg);
        promote(&mut fn_, &cfg, &uses_pre, None).unwrap();
        let uses_post_promote = filluse(&mut fn_, &cfg);
        assert_eq!(uses_post_promote.ndef(slot_x), 3);

        let next_tmp = fn_.tmps.len();
        let interner = StringInterner::new();
        let mut dbg_buf = Vec::new();
        let dom_info = {
            let mut dbg = DebugCtx {
                flags: DebugFlags::N | DebugFlags::L,
                interner: &interner,
                out: &mut dbg_buf,
            };
            ssa(
                &mut fn_,
                &cfg,
                &uses_post_promote,
                &MockTarget,
                Some(&mut dbg),
            )
            .unwrap()
        };

        let uses_post_ssa = filluse(&mut fn_, &cfg);
        ssacheck(&fn_, &cfg, &dom_info, &uses_post_ssa).unwrap();

        assert_eq!(fn_.blks[b_hdr].phis.len(), 1);
        assert_eq!(fn_.blks[b_latch].phis.len(), 1);
        assert_eq!(fn_.blks[b_exit].phis.len(), 0);
        assert_eq!(fn_.blks[b_then].phis.len(), 0);
        assert_eq!(fn_.blks[b_else].phis.len(), 0);

        let hdr_phi = &fn_.blks[b_hdr].phis[0];
        let latch_phi = &fn_.blks[b_latch].phis[0];
        assert_eq!(hdr_phi.cls, ValCls::Kw);
        assert_eq!(latch_phi.cls, ValCls::Kw);

        let x_start = fn_.blks[b_start].ins[3].to;
        let x_then = fn_.blks[b_then].ins[2].to;
        let x_else = fn_.blks[b_else].ins[0].to;
        assert_eq!(
            hdr_phi.args,
            vec![(b_start, x_start), (b_latch, latch_phi.to)]
        );
        assert_eq!(latch_phi.args, vec![(b_then, x_then), (b_else, x_else)]);
        assert_eq!(fn_.blks[b_then].ins[0].arg[0], hdr_phi.to);
        assert_eq!(fn_.blks[b_exit].ins[0].arg[0], hdr_phi.to);

        let dead_start_def = fn_.blks[b_start].ins[4].to;
        let dead_then_def = fn_.blks[b_then].ins[3].to;
        assert_eq!(dead_start_def, Ref::Tmp(TmpId::from_index(next_tmp)));
        assert_eq!(dead_then_def, Ref::Tmp(TmpId::from_index(next_tmp + 1)));

        let mut expected_dbg = Vec::new();
        writeln!(&mut expected_dbg, "\n> Dominators:").unwrap();
        fn_.rpo.iter().copied().for_each(|b1| {
            if !dom_info.dom_children[b1].is_empty() {
                write!(&mut expected_dbg, "{:>10}:", fn_.blks[b1].name).unwrap();
                dom_info.dom_children[b1].iter().copied().for_each(|child| {
                    write!(&mut expected_dbg, " {}", fn_.blks[child].name).unwrap();
                });
                writeln!(&mut expected_dbg).unwrap();
            }
        });
        writeln!(&mut expected_dbg, "\n> After SSA construction:").unwrap();
        print_fn(&fn_, &interner, &mut expected_dbg).unwrap();
        assert_eq!(
            String::from_utf8(dbg_buf).unwrap(),
            String::from_utf8(expected_dbg).unwrap()
        );
    }

    #[test]
    fn ssacheck_catches_all_ssa_violations_and_filluse_tracks_widths_and_phicls() {
        let mut ok_fn = make_fn("ssa_valid");
        let b0 = ok_fn.blks.push(Blk::new("start"));
        let b1 = ok_fn.blks.push(Blk::new("left"));
        let b2 = ok_fn.blks.push(Blk::new("right"));
        let b3 = ok_fn.blks.push(Blk::new("join"));
        ok_fn.start = b0;

        let p_sb = add_named_tmp(&mut ok_fn, "p_sb", Cls::Kw);
        let p_ptr = add_named_tmp(&mut ok_fn, "p_ptr", Cls::Kl);
        let ld_sw_w = add_named_tmp(&mut ok_fn, "ld_sw_w", Cls::Kw);
        let ld_sw_l = add_named_tmp(&mut ok_fn, "ld_sw_l", Cls::Kl);
        let cmp_v = add_named_tmp(&mut ok_fn, "cmp_v", Cls::Kw);
        let ext_uh = add_named_tmp(&mut ok_fn, "ext_uh", Cls::Kw);
        let phi_res = add_named_tmp(&mut ok_fn, "phi_res", Cls::Kw);

        ok_fn.blks[b0].ins = vec![
            Ins::new(Op::Parsb, ValCls::Kw, Ref::Tmp(p_sb), Ref::None, Ref::None),
            Ins::new(Op::Par, ValCls::Kl, Ref::Tmp(p_ptr), Ref::None, Ref::None),
            Ins::new(
                Op::Loadsw,
                ValCls::Kw,
                Ref::Tmp(ld_sw_w),
                Ref::Tmp(p_ptr),
                Ref::None,
            ),
            Ins::new(
                Op::Loadsw,
                ValCls::Kl,
                Ref::Tmp(ld_sw_l),
                Ref::Tmp(p_ptr),
                Ref::None,
            ),
            Ins::new(
                Op::Ceqw,
                ValCls::Kw,
                Ref::Tmp(cmp_v),
                Ref::Tmp(p_sb),
                Ref::Tmp(ld_sw_w),
            ),
            Ins::new(
                Op::Extuh,
                ValCls::Kw,
                Ref::Tmp(ext_uh),
                Ref::Tmp(p_sb),
                Ref::None,
            ),
        ];
        ok_fn.blks[b0].jmp = Jmp::new(JmpKind::Jnz, Ref::Tmp(cmp_v));
        ok_fn.blks[b0].s1 = Some(b1);
        ok_fn.blks[b0].s2 = Some(b2);

        ok_fn.blks[b1].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        ok_fn.blks[b1].s1 = Some(b3);
        ok_fn.blks[b2].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        ok_fn.blks[b2].s1 = Some(b3);

        ok_fn.blks[b3].phis.push(Phi {
            to: Ref::Tmp(phi_res),
            cls: ValCls::Kw,
            args: vec![(b1, Ref::Tmp(p_sb)), (b2, Ref::Tmp(ext_uh))],
        });
        ok_fn.blks[b3].jmp = Jmp::new(JmpKind::Retw, Ref::Tmp(phi_res));

        let cfg = fillcfg(&mut ok_fn, None);
        let dom_info = filldom(&ok_fn, &cfg);
        let uses = filluse(&mut ok_fn, &cfg);
        assert_eq!(ok_fn.tmps[p_sb].width, Width::Sb);
        assert_eq!(ok_fn.tmps[ld_sw_w].width, Width::Full);
        assert_eq!(ok_fn.tmps[ld_sw_l].width, Width::Sw);
        assert_eq!(ok_fn.tmps[cmp_v].width, Width::Ub);
        assert_eq!(ok_fn.tmps[ext_uh].width, Width::Uh);
        let cls_root = phicls(phi_res, &mut ok_fn.tmps);
        assert_eq!(phicls(p_sb, &mut ok_fn.tmps), cls_root);
        assert_eq!(phicls(ext_uh, &mut ok_fn.tmps), cls_root);
        assert_eq!(ssacheck(&ok_fn, &cfg, &dom_info, &uses).ok(), Some(()));

        let mut dup = make_fn("ssa_dup");
        let b0 = dup.blks.push(Blk::new("start"));
        dup.start = b0;
        let v = add_named_tmp(&mut dup, "dup_v", Cls::Kw);
        let c1 = Ref::Con(dup.get_con(1));
        dup.blks[b0].ins = vec![
            Ins::new(Op::Copy, ValCls::Kw, Ref::Tmp(v), c1, Ref::None),
            Ins::new(Op::Copy, ValCls::Kw, Ref::Tmp(v), c1, Ref::None),
        ];
        dup.blks[b0].jmp = Jmp::new(JmpKind::Retw, Ref::Tmp(v));
        let cfg = fillcfg(&mut dup, None);
        let dom_info = filldom(&dup, &cfg);
        let uses = filluse(&mut dup, &cfg);
        match ssacheck(&dup, &cfg, &dom_info, &uses).unwrap_err() {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "ssa_dup");
                assert_eq!(message, "ssa temporary %dup_v defined more than once");
            }
            other => panic!("expected InvalidInput, got {other:?}"),
        }

        let mut undef = make_fn("ssa_undef");
        let b0 = undef.blks.push(Blk::new("start"));
        undef.start = b0;
        let ghost = add_named_tmp(&mut undef, "ghost", Cls::Kw);
        undef.blks[b0].jmp = Jmp::new(JmpKind::Retw, Ref::Tmp(ghost));
        let cfg = fillcfg(&mut undef, None);
        let dom_info = filldom(&undef, &cfg);
        let uses = filluse(&mut undef, &cfg);
        match ssacheck(&undef, &cfg, &dom_info, &uses).unwrap_err() {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "ssa_undef");
                assert_eq!(message, "ssa temporary %ghost is used undefined in @start");
            }
            other => panic!("expected InvalidInput, got {other:?}"),
        }

        let mut ubd = make_fn("ssa_ubd");
        let b0 = ubd.blks.push(Blk::new("start"));
        ubd.start = b0;
        let late = add_named_tmp(&mut ubd, "late", Cls::Kw);
        let early = add_named_tmp(&mut ubd, "early", Cls::Kw);
        let c1 = Ref::Con(ubd.get_con(1));
        ubd.blks[b0].ins = vec![
            Ins::new(Op::Add, ValCls::Kw, Ref::Tmp(early), Ref::Tmp(late), c1),
            Ins::new(Op::Copy, ValCls::Kw, Ref::Tmp(late), c1, Ref::None),
        ];
        ubd.blks[b0].jmp = Jmp::new(JmpKind::Retw, Ref::Tmp(early));
        let cfg = fillcfg(&mut ubd, None);
        let dom_info = filldom(&ubd, &cfg);
        let uses = filluse(&mut ubd, &cfg);
        match ssacheck(&ubd, &cfg, &dom_info, &uses).unwrap_err() {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "ssa_ubd");
                assert_eq!(message, "ssa temporary %late is used undefined in @start");
            }
            other => panic!("expected InvalidInput, got {other:?}"),
        }

        let mut self_use = make_fn("ssa_self");
        let b0 = self_use.blks.push(Blk::new("start"));
        self_use.start = b0;
        let sv = add_named_tmp(&mut self_use, "sv", Cls::Kw);
        let c1 = Ref::Con(self_use.get_con(1));
        self_use.blks[b0].ins = vec![Ins::new(
            Op::Add,
            ValCls::Kw,
            Ref::Tmp(sv),
            Ref::Tmp(sv),
            c1,
        )];
        self_use.blks[b0].jmp = Jmp::new(JmpKind::Retw, Ref::Tmp(sv));
        let cfg = fillcfg(&mut self_use, None);
        let dom_info = filldom(&self_use, &cfg);
        let uses = filluse(&mut self_use, &cfg);
        match ssacheck(&self_use, &cfg, &dom_info, &uses).unwrap_err() {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "ssa_self");
                assert_eq!(message, "ssa temporary %sv is used undefined in @start");
            }
            other => panic!("expected InvalidInput, got {other:?}"),
        }

        let mut nd = make_fn("ssa_nondom");
        let b0 = nd.blks.push(Blk::new("start"));
        let b1 = nd.blks.push(Blk::new("left"));
        let b2 = nd.blks.push(Blk::new("right"));
        let b3 = nd.blks.push(Blk::new("join"));
        nd.start = b0;

        let cond = add_named_tmp(&mut nd, "c", Cls::Kw);
        let lv = add_named_tmp(&mut nd, "lv", Cls::Kw);
        let pv = add_named_tmp(&mut nd, "pv", Cls::Kw);
        let c1 = Ref::Con(nd.get_con(1));
        nd.blks[b0].ins = vec![Ins::new(
            Op::Par,
            ValCls::Kw,
            Ref::Tmp(cond),
            Ref::None,
            Ref::None,
        )];
        nd.blks[b0].jmp = Jmp::new(JmpKind::Jnz, Ref::Tmp(cond));
        nd.blks[b0].s1 = Some(b1);
        nd.blks[b0].s2 = Some(b2);

        nd.blks[b1].ins = vec![Ins::new(Op::Copy, ValCls::Kw, Ref::Tmp(lv), c1, Ref::None)];
        nd.blks[b1].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        nd.blks[b1].s1 = Some(b3);

        nd.blks[b2].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        nd.blks[b2].s1 = Some(b3);

        nd.blks[b3].phis.push(Phi {
            to: Ref::Tmp(pv),
            cls: ValCls::Kw,
            args: vec![(b1, Ref::Tmp(lv)), (b2, Ref::Tmp(lv))],
        });
        nd.blks[b3].jmp = Jmp::new(JmpKind::Retw, Ref::Tmp(pv));

        let cfg = fillcfg(&mut nd, None);
        let dom_info = filldom(&nd, &cfg);
        let uses = filluse(&mut nd, &cfg);
        match ssacheck(&nd, &cfg, &dom_info, &uses).unwrap_err() {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "ssa_nondom");
                assert_eq!(message, "ssa temporary %lv is used undefined in @join");
            }
            other => panic!("expected InvalidInput, got {other:?}"),
        }
    }

    #[test]
    fn cfg_reaches_ifgraph_and_simplcfg_phi_pred_rewrite() {
        let mut fn_ = make_fn("cfg_helpers");
        let b_start = fn_.blks.push(Blk::new("start"));
        let b_then = fn_.blks.push(Blk::new("then"));
        let b_then2 = fn_.blks.push(Blk::new("then2"));
        let b_else = fn_.blks.push(Blk::new("else"));
        let b_join = fn_.blks.push(Blk::new("join"));
        fn_.start = b_start;

        let cond = add_named_tmp(&mut fn_, "c", Cls::Kw);
        let phi_v = add_named_tmp(&mut fn_, "pv", Cls::Kw);
        let c1 = Ref::Con(fn_.get_con(1));
        let c2 = Ref::Con(fn_.get_con(2));

        fn_.blks[b_start].ins.push(Ins::new(
            Op::Par,
            ValCls::Kw,
            Ref::Tmp(cond),
            Ref::None,
            Ref::None,
        ));
        fn_.blks[b_start].jmp = Jmp::new(JmpKind::Jnz, Ref::Tmp(cond));
        fn_.blks[b_start].s1 = Some(b_then);
        fn_.blks[b_start].s2 = Some(b_else);

        fn_.blks[b_then].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        fn_.blks[b_then].s1 = Some(b_then2);

        fn_.blks[b_then2].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        fn_.blks[b_then2].s1 = Some(b_join);

        fn_.blks[b_else].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        fn_.blks[b_else].s1 = Some(b_join);

        fn_.blks[b_join].phis.push(Phi {
            to: Ref::Tmp(phi_v),
            cls: ValCls::Kw,
            args: vec![(b_then2, c1), (b_else, c2)],
        });
        fn_.blks[b_join].jmp = Jmp::new(JmpKind::Retw, Ref::Tmp(phi_v));

        let mut cfg = fillcfg(&mut fn_, None);
        assert!(reaches(&fn_, b_start, b_join));
        assert!(reaches_not_via(&fn_, b_start, b_join, b_then));
        assert!(!reaches_not_via(&fn_, b_then, b_join, b_then2));
        assert_eq!(ifgraph(b_start, &fn_, &cfg), None);

        simplcfg(&mut fn_, &mut cfg, None);
        assert_eq!(
            fn_.blks[b_join].phis[0].args,
            vec![(b_then, c1), (b_else, c2)]
        );
        assert_eq!(ifgraph(b_start, &fn_, &cfg), Some((b_then, b_else, b_join)));
    }

    #[test]
    fn ssa_local_redef_use_and_class_conflict_error() {
        let mut fn_ = make_fn("ssa_local");
        let b_start = fn_.blks.push(Blk::new("start"));
        let b_left = fn_.blks.push(Blk::new("left"));
        let b_right = fn_.blks.push(Blk::new("right"));
        fn_.start = b_start;

        let cond = add_named_tmp(&mut fn_, "c", Cls::Kw);
        let x = add_named_tmp(&mut fn_, "x", Cls::Kw);
        let y = add_named_tmp(&mut fn_, "y", Cls::Kw);
        let c1 = Ref::Con(fn_.get_con(1));
        let c2 = Ref::Con(fn_.get_con(2));

        fn_.blks[b_start].ins = vec![Ins::new(
            Op::Par,
            ValCls::Kw,
            Ref::Tmp(cond),
            Ref::None,
            Ref::None,
        )];
        fn_.blks[b_start].jmp = Jmp::new(JmpKind::Jnz, Ref::Tmp(cond));
        fn_.blks[b_start].s1 = Some(b_left);
        fn_.blks[b_start].s2 = Some(b_right);

        fn_.blks[b_left].ins = vec![
            Ins::new(Op::Copy, ValCls::Kw, Ref::Tmp(x), c1, Ref::None),
            Ins::new(Op::Add, ValCls::Kw, Ref::Tmp(y), Ref::Tmp(x), c2),
        ];
        fn_.blks[b_left].jmp = Jmp::new(JmpKind::Retw, Ref::Tmp(x));

        fn_.blks[b_right].ins = vec![Ins::new(Op::Copy, ValCls::Kw, Ref::Tmp(x), c2, Ref::None)];
        fn_.blks[b_right].jmp = Jmp::new(JmpKind::Retw, Ref::Tmp(x));

        let cfg = fillcfg(&mut fn_, None);
        let uses_pre = filluse(&mut fn_, &cfg);
        let next_tmp = fn_.tmps.len();
        let dom_info = ssa(&mut fn_, &cfg, &uses_pre, &MockTarget, None).unwrap();
        let uses_post = filluse(&mut fn_, &cfg);
        ssacheck(&fn_, &cfg, &dom_info, &uses_post).unwrap();

        let left_x = fn_.blks[b_left].ins[0].to;
        let right_x = fn_.blks[b_right].ins[0].to;
        assert_eq!(right_x, Ref::Tmp(TmpId::from_index(next_tmp)));
        assert_eq!(left_x, Ref::Tmp(TmpId::from_index(next_tmp + 1)));
        assert_eq!(fn_.blks[b_left].ins[1].arg[0], left_x);
        assert_eq!(fn_.blks[b_left].jmp.arg, left_x);
        assert_eq!(fn_.blks[b_right].jmp.arg, right_x);

        let mut bad = make_fn("ssa_cls_conflict");
        let b0 = bad.blks.push(Blk::new("start"));
        let b1 = bad.blks.push(Blk::new("left"));
        let b2 = bad.blks.push(Blk::new("right"));
        let b3 = bad.blks.push(Blk::new("join"));
        bad.start = b0;

        let cond = add_named_tmp(&mut bad, "c", Cls::Kw);
        let mix = add_named_tmp(&mut bad, "mix", Cls::Kw);
        let c1 = Ref::Con(bad.get_con(1));
        bad.blks[b0].ins = vec![Ins::new(
            Op::Par,
            ValCls::Kw,
            Ref::Tmp(cond),
            Ref::None,
            Ref::None,
        )];
        bad.blks[b0].jmp = Jmp::new(JmpKind::Jnz, Ref::Tmp(cond));
        bad.blks[b0].s1 = Some(b1);
        bad.blks[b0].s2 = Some(b2);

        bad.blks[b1].ins = vec![Ins::new(Op::Copy, ValCls::Kw, Ref::Tmp(mix), c1, Ref::None)];
        bad.blks[b1].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        bad.blks[b1].s1 = Some(b3);

        bad.blks[b2].ins = vec![Ins::new(Op::Copy, ValCls::Kd, Ref::Tmp(mix), c1, Ref::None)];
        bad.blks[b2].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        bad.blks[b2].s1 = Some(b3);

        bad.blks[b3].jmp = Jmp::new(JmpKind::Retw, Ref::Tmp(mix));

        let bad_cfg = fillcfg(&mut bad, None);
        let bad_uses = filluse(&mut bad, &bad_cfg);
        match ssa(&mut bad, &bad_cfg, &bad_uses, &MockTarget, None).unwrap_err() {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "ssa_cls_conflict");
                assert_eq!(
                    message,
                    "conflicting classes for temporary %mix during SSA construction"
                );
            }
            other => panic!("expected InvalidInput, got {other:?}"),
        }
    }

    #[test]
    fn simplcfg_degenerate_jnz_same_target_preserves_successor_instructions() {
        let mut fn_ = make_fn("simpl_degen_jnz");
        let b_start = fn_.blks.push(Blk::new("start"));
        let b_t = fn_.blks.push(Blk::new("t"));
        let b_x = fn_.blks.push(Blk::new("x"));
        fn_.start = b_start;

        let cond = add_named_tmp(&mut fn_, "c", Cls::Kw);
        let r = add_named_tmp(&mut fn_, "r", Cls::Kw);
        let c1 = Ref::Con(fn_.get_con(1));
        let c2 = Ref::Con(fn_.get_con(2));

        fn_.blks[b_start].ins = vec![Ins::new(
            Op::Par,
            ValCls::Kw,
            Ref::Tmp(cond),
            Ref::None,
            Ref::None,
        )];
        fn_.blks[b_start].jmp = Jmp::new(JmpKind::Jnz, Ref::Tmp(cond));
        fn_.blks[b_start].s1 = Some(b_t);
        fn_.blks[b_start].s2 = Some(b_t);

        fn_.blks[b_t].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        fn_.blks[b_t].s1 = Some(b_x);

        fn_.blks[b_x].ins = vec![Ins::new(Op::Add, ValCls::Kw, Ref::Tmp(r), c1, c2)];
        fn_.blks[b_x].jmp = Jmp::new(JmpKind::Retw, Ref::Tmp(r));

        let mut cfg = fillcfg(&mut fn_, None);
        simplcfg(&mut fn_, &mut cfg, None);

        assert_eq!(fn_.rpo, vec![b_start]);
        assert_eq!(
            fn_.blks[b_start].ins,
            vec![
                Ins::new(Op::Par, ValCls::Kw, Ref::Tmp(cond), Ref::None, Ref::None),
                Ins::new(Op::Add, ValCls::Kw, Ref::Tmp(r), c1, c2),
            ]
        );
        assert_eq!(fn_.blks[b_start].jmp, Jmp::new(JmpKind::Retw, Ref::Tmp(r)));
        assert_eq!(fn_.blks[b_start].s1, None);
        assert_eq!(fn_.blks[b_start].s2, None);
    }

    #[test]
    fn compute_live_for_ssa_propagates_back_edge_with_zero_rglob() {
        let mut fn_ = Fn::new("live_self_loop", Lnk::default());
        fn_.bind_target_regs(ZeroRglobTarget.reg_info());
        let b_loop = fn_.blks.push(Blk::new("loop"));
        let b_exit = fn_.blks.push(Blk::new("exit"));
        fn_.start = b_loop;

        let cond = add_named_tmp(&mut fn_, "c", Cls::Kw);
        let x = add_named_tmp(&mut fn_, "x", Cls::Kw);
        let y = add_named_tmp(&mut fn_, "y", Cls::Kw);
        let c1 = Ref::Con(fn_.get_con(1));

        fn_.blks[b_loop].ins = vec![
            Ins::new(Op::Add, ValCls::Kw, Ref::Tmp(y), Ref::Tmp(x), c1),
            Ins::new(Op::Copy, ValCls::Kw, Ref::Tmp(x), Ref::Tmp(y), Ref::None),
        ];
        fn_.blks[b_loop].jmp = Jmp::new(JmpKind::Jnz, Ref::Tmp(cond));
        fn_.blks[b_loop].s1 = Some(b_loop);
        fn_.blks[b_loop].s2 = Some(b_exit);

        fn_.blks[b_exit].jmp = Jmp::new(JmpKind::Ret0, Ref::None);

        let cfg = fillcfg(&mut fn_, None);
        let live = compute_live_for_ssa(&fn_, &cfg, &ZeroRglobTarget);

        assert_eq!(
            live.out_[b_loop].iter_ones().collect::<Vec<_>>(),
            vec![cond.index(), x.index()]
        );
        assert_eq!(
            live.in_[b_loop].iter_ones().collect::<Vec<_>>(),
            vec![cond.index(), x.index()]
        );
        assert_eq!(
            live.out_[b_exit].iter_ones().collect::<Vec<_>>(),
            Vec::<usize>::new()
        );
        assert_eq!(
            live.in_[b_exit].iter_ones().collect::<Vec<_>>(),
            Vec::<usize>::new()
        );
    }

    #[test]
    fn ssacheck_rejects_cross_block_non_dominating_ins_and_jmp_uses_and_filluse_skips_dead_phi() {
        let mut nd_ins = make_fn("ssa_nondom_ins");
        let b0 = nd_ins.blks.push(Blk::new("start"));
        let b1 = nd_ins.blks.push(Blk::new("left"));
        let b2 = nd_ins.blks.push(Blk::new("right"));
        let b3 = nd_ins.blks.push(Blk::new("join"));
        nd_ins.start = b0;

        let cond = add_named_tmp(&mut nd_ins, "c", Cls::Kw);
        let lv = add_named_tmp(&mut nd_ins, "lv", Cls::Kw);
        let u = add_named_tmp(&mut nd_ins, "u", Cls::Kw);
        let c1 = Ref::Con(nd_ins.get_con(1));
        nd_ins.blks[b0].ins = vec![Ins::new(
            Op::Par,
            ValCls::Kw,
            Ref::Tmp(cond),
            Ref::None,
            Ref::None,
        )];
        nd_ins.blks[b0].jmp = Jmp::new(JmpKind::Jnz, Ref::Tmp(cond));
        nd_ins.blks[b0].s1 = Some(b1);
        nd_ins.blks[b0].s2 = Some(b2);
        nd_ins.blks[b1].ins = vec![Ins::new(Op::Copy, ValCls::Kw, Ref::Tmp(lv), c1, Ref::None)];
        nd_ins.blks[b1].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        nd_ins.blks[b1].s1 = Some(b3);
        nd_ins.blks[b2].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        nd_ins.blks[b2].s1 = Some(b3);
        nd_ins.blks[b3].ins = vec![Ins::new(Op::Add, ValCls::Kw, Ref::Tmp(u), Ref::Tmp(lv), c1)];
        nd_ins.blks[b3].jmp = Jmp::new(JmpKind::Retw, Ref::Tmp(u));

        let cfg = fillcfg(&mut nd_ins, None);
        let dom_info = filldom(&nd_ins, &cfg);
        let uses = filluse(&mut nd_ins, &cfg);
        match ssacheck(&nd_ins, &cfg, &dom_info, &uses).unwrap_err() {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "ssa_nondom_ins");
                assert_eq!(message, "ssa temporary %lv is used undefined in @join");
            }
            other => panic!("expected InvalidInput, got {other:?}"),
        }

        let mut nd_jmp = make_fn("ssa_nondom_jmp");
        let b0 = nd_jmp.blks.push(Blk::new("start"));
        let b1 = nd_jmp.blks.push(Blk::new("left"));
        let b2 = nd_jmp.blks.push(Blk::new("right"));
        let b3 = nd_jmp.blks.push(Blk::new("join"));
        nd_jmp.start = b0;

        let cond = add_named_tmp(&mut nd_jmp, "c", Cls::Kw);
        let lv = add_named_tmp(&mut nd_jmp, "lv", Cls::Kw);
        let c1 = Ref::Con(nd_jmp.get_con(1));
        nd_jmp.blks[b0].ins = vec![Ins::new(
            Op::Par,
            ValCls::Kw,
            Ref::Tmp(cond),
            Ref::None,
            Ref::None,
        )];
        nd_jmp.blks[b0].jmp = Jmp::new(JmpKind::Jnz, Ref::Tmp(cond));
        nd_jmp.blks[b0].s1 = Some(b1);
        nd_jmp.blks[b0].s2 = Some(b2);
        nd_jmp.blks[b1].ins = vec![Ins::new(Op::Copy, ValCls::Kw, Ref::Tmp(lv), c1, Ref::None)];
        nd_jmp.blks[b1].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        nd_jmp.blks[b1].s1 = Some(b3);
        nd_jmp.blks[b2].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        nd_jmp.blks[b2].s1 = Some(b3);
        nd_jmp.blks[b3].jmp = Jmp::new(JmpKind::Retw, Ref::Tmp(lv));

        let cfg = fillcfg(&mut nd_jmp, None);
        let dom_info = filldom(&nd_jmp, &cfg);
        let uses = filluse(&mut nd_jmp, &cfg);
        match ssacheck(&nd_jmp, &cfg, &dom_info, &uses).unwrap_err() {
            CompileError::InvalidInput { context, message } => {
                assert_eq!(context, "ssa_nondom_jmp");
                assert_eq!(message, "ssa temporary %lv is used undefined in @join");
            }
            other => panic!("expected InvalidInput, got {other:?}"),
        }

        let mut dead_phi_fn = make_fn("dead_phi");
        let b0 = dead_phi_fn.blks.push(Blk::new("start"));
        dead_phi_fn.start = b0;
        let dp = add_named_tmp(&mut dead_phi_fn, "dp", Cls::Kw);
        dead_phi_fn.blks[b0].phis.push(Phi {
            to: Ref::Tmp(dp),
            cls: ValCls::Kw,
            args: Vec::new(),
        });
        dead_phi_fn.blks[b0].jmp = Jmp::new(JmpKind::Ret0, Ref::None);
        let cfg = fillcfg(&mut dead_phi_fn, None);
        let dom_info = filldom(&dead_phi_fn, &cfg);
        let uses = filluse(&mut dead_phi_fn, &cfg);
        assert_eq!(uses.ndef(dp), 0);
        assert_eq!(
            ssacheck(&dead_phi_fn, &cfg, &dom_info, &uses).ok(),
            Some(())
        );
    }

    #[test]
    fn fillcfg_deduplicates_identical_jnz_successors_and_lca_handles_unreachable() {
        let mut fn_ = make_fn("dedup_preds");
        let b_start = fn_.blks.push(Blk::new("start"));
        let b_same = fn_.blks.push(Blk::new("same"));
        let b_dead = fn_.blks.push(Blk::new("dead"));
        fn_.start = b_start;

        let cond = add_named_tmp(&mut fn_, "c", Cls::Kw);
        fn_.blks[b_start].ins = vec![Ins::new(
            Op::Par,
            ValCls::Kw,
            Ref::Tmp(cond),
            Ref::None,
            Ref::None,
        )];
        fn_.blks[b_start].jmp = Jmp::new(JmpKind::Jnz, Ref::Tmp(cond));
        fn_.blks[b_start].s1 = Some(b_same);
        fn_.blks[b_start].s2 = Some(b_same);
        fn_.blks[b_same].jmp = Jmp::new(JmpKind::Ret0, Ref::None);
        fn_.blks[b_dead].jmp = Jmp::new(JmpKind::Ret0, Ref::None);

        let cfg = fillcfg(&mut fn_, None);
        assert_eq!(fn_.rpo, vec![b_start, b_same]);
        assert_eq!(cfg.preds[b_same], vec![b_start]);

        let dom_info = filldom(&fn_, &cfg);
        assert_eq!(lca(Some(b_dead), Some(b_start), &dom_info), None);
        assert_eq!(lca(Some(b_dead), Some(b_same), &dom_info), None);
        assert_eq!(lca(Some(b_dead), Some(b_dead), &dom_info), Some(b_dead));
    }

    #[test]
    fn promote_edge_cases_cross_width_self_store_and_cast_rewrites() {
        let mut fn_ = make_fn("promote_edges");
        let b0 = fn_.blks.push(Blk::new("start"));
        fn_.start = b0;

        let fs = add_named_tmp(&mut fn_, "fs", Cls::Ks);
        let vl = add_named_tmp(&mut fn_, "vl", Cls::Kl);
        let slot_cw_sw = add_named_tmp(&mut fn_, "scw_sw", Cls::Kl);
        let slot_cw_uw = add_named_tmp(&mut fn_, "scw_uw", Cls::Kl);
        let slot_self = add_named_tmp(&mut fn_, "sself", Cls::Kl);
        let slot_ld = add_named_tmp(&mut fn_, "sld", Cls::Kl);
        let slot_sw = add_named_tmp(&mut fn_, "ssw", Cls::Kl);
        let out_cw_sw = add_named_tmp(&mut fn_, "ocw_sw", Cls::Kl);
        let out_cw_uw = add_named_tmp(&mut fn_, "ocw_uw", Cls::Kl);
        let out_d = add_named_tmp(&mut fn_, "od", Cls::Kd);
        let out_w = add_named_tmp(&mut fn_, "ow", Cls::Kw);
        let c4 = Ref::Con(fn_.get_con(4));
        let c8 = Ref::Con(fn_.get_con(8));

        fn_.blks[b0].ins = vec![
            Ins::new(Op::Par, ValCls::Ks, Ref::Tmp(fs), Ref::None, Ref::None),
            Ins::new(Op::Par, ValCls::Kl, Ref::Tmp(vl), Ref::None, Ref::None),
            Ins::new(Op::Alloc4, ValCls::Kl, Ref::Tmp(slot_cw_sw), c4, Ref::None),
            Ins::new(
                Op::Stores,
                ValCls::Ks,
                Ref::None,
                Ref::Tmp(fs),
                Ref::Tmp(slot_cw_sw),
            ),
            Ins::new(
                Op::Loadsw,
                ValCls::Kl,
                Ref::Tmp(out_cw_sw),
                Ref::Tmp(slot_cw_sw),
                Ref::None,
            ),
            Ins::new(Op::Alloc4, ValCls::Kl, Ref::Tmp(slot_cw_uw), c4, Ref::None),
            Ins::new(
                Op::Stores,
                ValCls::Ks,
                Ref::None,
                Ref::Tmp(fs),
                Ref::Tmp(slot_cw_uw),
            ),
            Ins::new(
                Op::Loaduw,
                ValCls::Kl,
                Ref::Tmp(out_cw_uw),
                Ref::Tmp(slot_cw_uw),
                Ref::None,
            ),
            Ins::new(Op::Alloc8, ValCls::Kl, Ref::Tmp(slot_self), c8, Ref::None),
            Ins::new(
                Op::Storel,
                ValCls::Kl,
                Ref::None,
                Ref::Tmp(slot_self),
                Ref::Tmp(slot_self),
            ),
            Ins::new(Op::Alloc8, ValCls::Kl, Ref::Tmp(slot_ld), c8, Ref::None),
            Ins::new(
                Op::Storel,
                ValCls::Kl,
                Ref::None,
                Ref::Tmp(vl),
                Ref::Tmp(slot_ld),
            ),
            Ins::new(
                Op::Load,
                ValCls::Kd,
                Ref::Tmp(out_d),
                Ref::Tmp(slot_ld),
                Ref::None,
            ),
            Ins::new(Op::Alloc4, ValCls::Kl, Ref::Tmp(slot_sw), c4, Ref::None),
            Ins::new(
                Op::Stores,
                ValCls::Ks,
                Ref::None,
                Ref::Tmp(fs),
                Ref::Tmp(slot_sw),
            ),
            Ins::new(
                Op::Loadsw,
                ValCls::Kw,
                Ref::Tmp(out_w),
                Ref::Tmp(slot_sw),
                Ref::None,
            ),
        ];
        fn_.blks[b0].jmp = Jmp::new(JmpKind::Retw, Ref::Tmp(out_w));

        let cfg = fillcfg(&mut fn_, None);
        let uses = filluse(&mut fn_, &cfg);
        promote(&mut fn_, &cfg, &uses, None).unwrap();

        assert_eq!(
            fn_.blks[b0].ins,
            vec![
                Ins::new(Op::Par, ValCls::Ks, Ref::Tmp(fs), Ref::None, Ref::None),
                Ins::new(Op::Par, ValCls::Kl, Ref::Tmp(vl), Ref::None, Ref::None),
                Ins::new(Op::Alloc4, ValCls::Kl, Ref::Tmp(slot_cw_sw), c4, Ref::None),
                Ins::new(
                    Op::Stores,
                    ValCls::Ks,
                    Ref::None,
                    Ref::Tmp(fs),
                    Ref::Tmp(slot_cw_sw),
                ),
                Ins::new(
                    Op::Loadsw,
                    ValCls::Kl,
                    Ref::Tmp(out_cw_sw),
                    Ref::Tmp(slot_cw_sw),
                    Ref::None,
                ),
                Ins::new(Op::Alloc4, ValCls::Kl, Ref::Tmp(slot_cw_uw), c4, Ref::None),
                Ins::new(
                    Op::Stores,
                    ValCls::Ks,
                    Ref::None,
                    Ref::Tmp(fs),
                    Ref::Tmp(slot_cw_uw),
                ),
                Ins::new(
                    Op::Loaduw,
                    ValCls::Kl,
                    Ref::Tmp(out_cw_uw),
                    Ref::Tmp(slot_cw_uw),
                    Ref::None,
                ),
                Ins::new(Op::Alloc8, ValCls::Kl, Ref::Tmp(slot_self), c8, Ref::None),
                Ins::new(
                    Op::Storel,
                    ValCls::Kl,
                    Ref::None,
                    Ref::Tmp(slot_self),
                    Ref::Tmp(slot_self),
                ),
                Ins::nop(),
                Ins::new(
                    Op::Copy,
                    ValCls::Kl,
                    Ref::Tmp(slot_ld),
                    Ref::Tmp(vl),
                    Ref::None,
                ),
                Ins::new(
                    Op::Cast,
                    ValCls::Kd,
                    Ref::Tmp(out_d),
                    Ref::Tmp(slot_ld),
                    Ref::None,
                ),
                Ins::nop(),
                Ins::new(
                    Op::Copy,
                    ValCls::Ks,
                    Ref::Tmp(slot_sw),
                    Ref::Tmp(fs),
                    Ref::None,
                ),
                Ins::new(
                    Op::Cast,
                    ValCls::Kw,
                    Ref::Tmp(out_w),
                    Ref::Tmp(slot_sw),
                    Ref::None,
                ),
            ]
        );
    }

    #[test]
    fn ssa_get_stk_emits_undef_on_partially_uninitialized_path() {
        let mut fn_ = make_fn("ssa_partial_undef");
        let b_start = fn_.blks.push(Blk::new("start"));
        let b_left = fn_.blks.push(Blk::new("left"));
        let b_right = fn_.blks.push(Blk::new("right"));
        let b_join = fn_.blks.push(Blk::new("join"));
        fn_.start = b_start;

        let cond = add_named_tmp(&mut fn_, "c", Cls::Kw);
        let x = add_named_tmp(&mut fn_, "x", Cls::Kw);
        let c7 = Ref::Con(fn_.get_con(7));

        fn_.blks[b_start].ins = vec![Ins::new(
            Op::Par,
            ValCls::Kw,
            Ref::Tmp(cond),
            Ref::None,
            Ref::None,
        )];
        fn_.blks[b_start].jmp = Jmp::new(JmpKind::Jnz, Ref::Tmp(cond));
        fn_.blks[b_start].s1 = Some(b_left);
        fn_.blks[b_start].s2 = Some(b_right);

        fn_.blks[b_left].ins = vec![Ins::new(Op::Copy, ValCls::Kw, Ref::Tmp(x), c7, Ref::None)];
        fn_.blks[b_left].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        fn_.blks[b_left].s1 = Some(b_join);

        fn_.blks[b_right].jmp = Jmp::new(JmpKind::Jmp, Ref::None);
        fn_.blks[b_right].s1 = Some(b_join);

        fn_.blks[b_join].jmp = Jmp::new(JmpKind::Retw, Ref::Tmp(x));

        let cfg = fillcfg(&mut fn_, None);
        let uses_pre = filluse(&mut fn_, &cfg);
        let next_tmp = fn_.tmps.len();
        let dom_info = ssa(&mut fn_, &cfg, &uses_pre, &MockTarget, None).unwrap();
        let uses_post = filluse(&mut fn_, &cfg);
        ssacheck(&fn_, &cfg, &dom_info, &uses_post).unwrap();

        let x_left = Ref::Tmp(TmpId::from_index(next_tmp));
        let x_join = Ref::Tmp(TmpId::from_index(next_tmp + 1));
        assert_eq!(Ref::UNDEF, Ref::Con(ConId(0)));
        assert_eq!(
            fn_.blks[b_join].phis,
            vec![Phi {
                to: x_join,
                cls: ValCls::Kw,
                args: vec![(b_right, Ref::UNDEF), (b_left, x_left)],
            }]
        );
        assert_eq!(fn_.blks[b_join].jmp, Jmp::new(JmpKind::Retw, x_join));
    }
}
