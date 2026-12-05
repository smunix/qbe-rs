//! Target-shared ABI helper passes.

use qbe_ir::{BlkId, Fn, JmpKind, Op};

/// Eliminates sub-word ABI parameter, argument, and return variants (`abi.c:elimsb`).
pub fn elimsb(fn_: &mut Fn) {
    let blocks: Vec<BlkId> = if fn_.rpo.is_empty() {
        fn_.blks.indices().collect()
    } else {
        fn_.rpo.clone()
    };

    blocks.into_iter().for_each(|bid| {
        let blk = &mut fn_.blks[bid];
        blk.ins.iter_mut().for_each(|ins| {
            if ins.op.is_arg_bh() {
                ins.op = Op::Arg;
            }
            if ins.op.is_par_bh() {
                ins.op = Op::Par;
            }
        });
        if blk.jmp.kind.is_ret_bh() {
            blk.jmp.kind = JmpKind::Retw;
        }
    });
}
