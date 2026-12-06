#import "template.typ": *

#show: doc => systems-doc(
  title: "qbe-rs: Architecture, Formal Invariants, and Empirical Verification",
  subtitle: "A Pure-Rust, Memory-Safe Port of the QBE Optimizing Compiler Backend Across Six ABI Targets",
  chapter-label: "ARCHITECTURAL TREATISE",
  author: "Providence Salumu",
  role: "Principal Systems Engineer",
  date: "December 5, 2026",
  abstract: [
    `qbe-rs` is a clean-room, pure-Rust re-architecture of Quentin Carbonneaux's QBE optimizing compiler backend (`16,106` lines of C across `37` files), expanded into a modular six-crate Cargo workspace (`41,898` lines of Rust across `60` crate source files: `24,596` non-test production lines plus `17,302` inline `#[cfg(test)]` unit-test lines) packaged with hermetic Nix flakes (`oxalica/rust-overlay` and `ipetkov/crane`). This treatise documents the physical memory architecture of its disjoint dense arenas, formal proofs of $O(|A|)$ run-length encoded type layout, single-rounding C99 hexadecimal floating-point parsing, and `LiveInfo` to `RegLiveInfo` linear typestate safety. It dissects the `43`/`38`-pass SSA optimization and register-allocation pipeline, proves the soundness of all `13` production imperative loops across `9` justified sites, deconstructs all six target backends (`arm64`, `arm64_apple`, `amd64_sysv`, `amd64_apple`, `amd64_win`, `rv64`) including upstream ABI bugfixes (`D-C5`, `A-F7`, `A-F9`, Ledger `#10`), and reports live empirical latency, assembly instruction-count parity (`4,502 / 4,498 = 1.0009x`), and peak resident memory (`2,224 KiB` delta on a `1 GiB` RLE aggregate) measured on an idle `aarch64-linux` host.
  ],
  doc,
)

#pagebreak()

// ============================================================================
// BRIEF CONTENTS
// ============================================================================
#block(width: 100%)[
  #v(0.2cm)
  #text(font: heading-font, size: 16pt, weight: "bold", fill: oreilly-black)[BRIEF CONTENTS]
  #v(3pt)
  #text(font: text-font, size: 9.5pt, style: "italic", fill: oreilly-muted)[
    High-Level Part Organization Across Eight Technical Chapters and Upstream References
  ]
  #v(6pt)
  #line(length: 42%, stroke: 0.6pt + oreilly-red)
  #v(14pt)
  #grid(
    columns: (auto, 1fr),
    row-gutter: 14pt,
    column-gutter: 12pt,
    text(font: heading-font, size: 9.2pt, weight: "bold", fill: oreilly-red)[PART I],
    [
      #text(font: heading-font, size: 9.5pt, weight: "bold", fill: oreilly-black)[
        Core IR & Ownership Architecture
      ] \
      #text(font: text-font, size: 8.4pt, fill: oreilly-muted)[
        Chapters 1–2 | Six-crate acyclic workspace DAG, disjoint dense `Fn` arenas, `Ref`/`Con` int-vs-float deduplication, `EmitContext` multi-file threading, $O(|A|)$ RLE aggregate types, `Align` & `N_ALIGN = 3`, structured `CompileError` taxonomy.
      ]
    ],
    text(font: heading-font, size: 9.2pt, weight: "bold", fill: oreilly-red)[PART II],
    [
      #text(font: heading-font, size: 9.5pt, weight: "bold", fill: oreilly-black)[
        Front-End & Middle-End Passes
      ] \
      #text(font: text-font, size: 8.4pt, fill: oreilly-muted)[
        Chapters 3–4 | Two-stage `chumsky` (`pratt`) parser, single-rounding C99 hex-float proof, undocumented QBE extensions, `typecheck()`, `43`/`38`-pass SSA & regalloc pipeline, `UseInfo` tombstoning (`DR3-1`), `LiveInfo` to `RegLiveInfo` typestate, `rega::pmrec`, and the §6 Loop Justification Matrix.
      ]
    ],
    text(font: heading-font, size: 9.2pt, weight: "bold", fill: oreilly-red)[PART III],
    [
      #text(font: heading-font, size: 9.5pt, weight: "bold", fill: oreilly-black)[
        Six-Target Backends & ABI Engineering
      ] \
      #text(font: text-font, size: 8.4pt, fill: oreilly-muted)[
        Chapters 5–6 | Zero-cost static `Target` dispatch, ARM64/Apple HFA & `x18` reservation, AMD64 SysV/Apple eightbyte ABI, Win64 four-bugfix deconstruction (`D-C5`/`A-F7`), RV64 LP64D strict `>` proof (`A-F9`), algebraic `amd64/addr_match.rs`, RV64 `t6`/`ft11` slot copy (Ledger `#10`), immutable `&Fn` GAS emission, TLS/`extern` matrix.
      ]
    ],
    text(font: heading-font, size: 9.2pt, weight: "bold", fill: oreilly-red)[PART IV],
    [
      #text(font: heading-font, size: 9.5pt, weight: "bold", fill: oreilly-black)[
        Verification, Performance & Upstream References
      ] \
      #text(font: text-font, size: 8.4pt, fill: oreilly-muted)[
        Chapters 7–8 & References | Parallel `tempfile` harness, `tools/test.sh` oracle parity, six-target verification (`152/152` Nix tests), C QBE `die()`/`err()`/`assert()` classification, live `W6-1` `_slow.qbe` latency & `arm64` `1.0009x` asm-size telemetry, `VmHWM` RLE memory bounds, and landmark literature.
      ]
    ],
  )
]

#pagebreak()

// ============================================================================
// DETAILED TABLE OF CONTENTS
// ============================================================================
#outline(title: "Detailed Table of Contents", depth: 2)

#pagebreak()

// ============================================================================
// PART I
// ============================================================================
#part-divider(
  "I",
  "Core IR & Ownership Architecture",
  [How `qbe-rs` translates QBE's pointer-aliased C memory pools into borrow-checker-friendly dense typed arenas, $O(|A|)$ run-length encoded aggregate layouts, and a structured error contract with zero process aborts.],
  (
    ("Chapter 1", "Workspace DAG & Strongly Typed Dense Arenas"),
    ("Chapter 2", "Run-Length Encoded Types, Alignment & Error Contracts"),
  ),
)

= Chapter 1: Workspace DAG & Strongly Typed Dense Arenas

Porting an optimizing compiler from C99 to safe Rust is fundamentally an exercise in memory topology. Upstream C QBE achieves remarkable speed and compactness (`16,106` lines across `37` files) by routing nearly every allocation through two bump-allocated global pools (`PHeap` and `PFn`) and threading mutable raw pointers (`Blk *`, `Phi *`, `Ins *`, `Tmp *`, `Con *`) across cyclic control-flow graphs and overlapping analysis arrays. Translating those raw pointers naively into `Rc<RefCell<T>>` would destroy cache locality, obscure borrow lifetimes, and forfeit static aliasing guarantees. `qbe-rs` instead replaces pointer graphs with *disjoint, strongly typed dense arenas* paired with *epoch-scoped analysis side tables*.

#definition-box("Disjoint Dense Arena vs. Cyclic Pointer Graph", [
  A *Cyclic Pointer Graph* embeds successor pointers (`s1`, `s2`, `link`), predecessor lists, and pass-specific scratch metadata directly inside heap-allocated IR nodes, forcing every optimization pass to hold aliased mutable handles to the whole function. A *Disjoint Dense Arena* stores each IR entity category (`Blk`, `Tmp`, `Con`, `Addr`) in a separate contiguous `IndexVec<Id, T>` keyed by a `#[repr(transparent)]` newtype index (`BlkId`, `TmpId`, `ConId`, `MemId`), while relocating ephemeral analysis artifacts (`CfgInfo`, `UseInfo`, `DomInfo`, `AliasInfo`, `LiveInfo`) into separate `SecondaryMap<Id, V>` values whose lifetimes are bounded by the Rust borrow checker.
])

== Six-Crate Acyclic Workspace DAG

To keep compile times incremental and enforce strict architectural boundaries between representation, parsing, target-independent optimization, target lowering, orchestration, and CLI I/O, `qbe-rs` partitions its `41,898` lines of Rust (`60` files under `crates/*/src/`: `24,596` non-test production lines plus `17,302` inline `#[cfg(test)]` unit-test lines) into a six-crate directed acyclic graph. No crate may introduce a cycle or call `std::process::exit`; `qbe-cli/src/main.rs` returns `std::process::ExitCode` cleanly.

#figure(
  kind: image,
  block(width: 100%, breakable: false)[
    #align(center)[
      #step-node(
        "qbe-cli (1 file, 819 LOC)",
        subtitle: "clap CLI, stdio/file I/O, exit codes",
        fill: rgb("#fef2f2"),
        stroke: oreilly-red,
        width: 210pt,
      )
    ]
    #flow-arrow(label: "depends on qbe-driver", direction: "down", length: 10pt)
    #align(center)[
      #step-node(
        "qbe-driver (4 files, 922 LOC)",
        subtitle: "session.rs, pipeline.rs (43/38 passes), debug.rs",
        fill: rgb("#fff7ed"),
        stroke: rgb("#c2410c"),
        width: 210pt,
      )
    ]
    #flow-arrow(label: "orchestrates parse, opt, target", direction: "down", length: 10pt)
    #grid(
      columns: (1fr, 1fr),
      column-gutter: 10pt,
      row-gutter: 6pt,
      align(center)[
        #step-node(
          "qbe-parse (5 files, 4,508 LOC)",
          subtitle: "chumsky (pratt), lexer, desugar, typecheck",
          fill: rgb("#eff6ff"),
          stroke: rgb("#1d4ed8"),
          width: 168pt,
        )
      ],
      align(center)[
        #step-node(
          "qbe-target (19 files, 15,941 LOC)",
          subtitle: "arm64, amd64, rv64 (6 ABIs), addr_match",
          fill: rgb("#f0fdf4"),
          stroke: rgb("#15803d"),
          width: 168pt,
        )
      ],
    )
    #flow-arrow(label: "qbe-target uses qbe-opt helpers", direction: "down", length: 10pt)
    #align(center)[
      #step-node(
        "qbe-opt (17 files, 13,497 LOC)",
        subtitle: "cfg, ssa, loadopt, coalesce, gvn, gcm, spill, rega",
        fill: rgb("#f5f3ff"),
        stroke: rgb("#6d28d9"),
        width: 210pt,
      )
    ]
    #flow-arrow(label: "all crates depend on qbe-ir", direction: "down", length: 10pt)
    #align(center)[
      #step-node(
        "qbe-ir (14 files, 6,211 LOC)",
        subtitle: "Fn, Arena, Ref, Con, Typ, Align, EmitContext, Error",
        fill: rgb("#f4f4f5"),
        stroke: rgb("#18181b"),
        width: 210pt,
      )
    ]
  ],
  caption: [Six-crate acyclic workspace dependency graph in `qbe-rs` (measured directly from `crates/*/Cargo.toml` and `crates/*/src/**/*.rs`).],
)

The layering enforces three invariants by construction. First, `qbe-ir` has zero dependency on any parser or target crate (`itertools` and `thiserror` only), guaranteeing that IR data structures remain target-parametric via `TargetSpec` and `RegInfo`. Second, `qbe-parse` produces validated, target-independent `Module` structures before hardware registers are bound (`Fn::regs_bound == false`), allowing a single parsed representation to target any architecture. Third, `qbe-opt` depends exclusively on `qbe-ir`, so middle-end passes interact with backend register sets strictly through the `TargetSpec` trait rather than concrete ABI enums.

== Physical Memory Layout of `Fn` and Split-Borrow Disjointness

In C QBE (`all.h`), a `Fn` carries raw pointers (`Blk *start`, `Blk **rpo`, `Tmp *tmp`, `Con *con`, `Mem *mem`) whose elements cross-reference each other mutably during instruction selection and register allocation. In `qbe-rs` (`crates/qbe-ir/src/ir.rs:496-515`), `Fn` owns four disjoint contiguous arenas plus scalar function metadata. Because Rust's borrow checker tracks field-level borrows across struct projections, a pass can simultaneously hold `&mut fn_.blks[bid]`, `&fn_.cons`, and `&mut fn_.tmps` without `E0502` aliasing conflicts.

#memory-layout(
  "Disjoint Field Layout of qbe_ir::Fn (crates/qbe-ir/src/ir.rs:496-515)",
  (
    ("Metadata", "name, lnk", "String, Lnk", "Symbol name and linkage flags (export, thread, section, align)."),
    ("Entry", "start", "BlkId", "Dense handle to entry block; never targeted by jumps."),
    ("Arena 1", "blks", "IndexVec<BlkId, Blk>", "Contiguous block pool owning Vec<Phi>, Vec<Ins>, and Jmp."),
    ("Arena 2", "tmps", "IndexVec<TmpId, Tmp>", "Slot 0..TMP0 (64) reserved for hardware regs; virtuals >= 64."),
    ("Arena 3", "cons", "IndexVec<ConId, Con>", "Deduplicated constants; ConId(0)=UNDEF, ConId(1)=CON_Z (0)."),
    ("Arena 4", "mems", "IndexVec<MemId, Addr>", "Target addressing-mode tuples (offset, base, index, scale)."),
    ("CFG Order", "rpo", "Vec<BlkId>", "Reachable blocks in reverse post-order; fn_.rpo[0] == start."),
    ("ABI State", "retty, retr, reg", "Option<TypId>, Ref, u64", "Return aggregate handle, return ref, live-in arg reg bitmask."),
    ("Frame", "slot, salign", "i32, Align", "Stack spill counter (4-byte slot units) and frame alignment."),
    ("Flags", "vararg, dynalloc, leaf, regs_bound, next_tmp_seq", "bool (x4), u32", "ABI/frame flags and deterministic per-function tmp suffix counter."),
  ),
  notes: [Every Arena is an `IndexVec<Id, T>` wrapping `Vec<T>` with zero heap indirection per element.],
)

Hardware registers occupy the fixed prefix `0..TMP0` (`TMP0 = 64` in `crates/qbe-ir/src/arena.rs`), matching C QBE's `Tmp0` convention while remaining statically typed. Before target lowering begins, `qbe-driver::pipeline::bind_target_regs` invokes `Fn::bind_target_regs` (`ir.rs:594-610`), writing `Cls::Kd` across `fpr0..(fpr0 + nfpr)` and `Cls::Kl` for integer registers, and setting `regs_bound = true`.

== `Ref`, `Con`, and Integer-vs-Float Constant Deduplication

A subtle hazard in C QBE arises from constant deduplication: integer `0i64`, IEEE-754 single-precision `+0.0f32` (`0x0000_0000`), and double-precision `+0.0f64` (`0x0000_0000_0000_0000`) share identical zero bit patterns, yet `amd64` and `arm64` instruction selectors must distinguish integer zero from floating-point zero when deciding whether to materialize a constant pool entry or emit `xorpd`/`fmov`. `qbe-rs` solves this at the type level by pairing raw bits with `FloatKind` (`Int`, `Single`, `Double` in `ir.rs:99-104`) inside `Con::Bits` (`ir.rs:138-149`), and starting deduplication scans at `ConId(1)` so sentinel `ConId(0)` (`Ref::UNDEF`, bits `0xdead_dead`) is never accidentally aliased by a user literal equal to `0xdead_dead`.

```rust
pub enum Con {
    #[default]
    Undef,                                               // ❶
    Bits { bits: u64, flt: FloatKind },                  // ❷
    Addr { sym: Sym, offset: i64 },                      // ❸
}

pub fn new_con(&mut self, c: Con) -> ConId {
    if let Some(rel) = self.cons.as_slice().get(1..)     // ❹
        .and_then(|s| s.iter().position(|e| *e == c))
    {
        return ConId::from_index(rel + 1);               // ❺
    }
    self.cons.push(c)
}
```
#code-callouts(
  [Represents the unset/default constant sentinel used for absent `Addr.offset` displacements (whereas `Fn::new` seeds `ConId(0)` / `Ref::UNDEF` with `Con::Bits { bits: 0xdead_dead, flt: FloatKind::Int }`, which is why ❹ skips index `0`).],
  [Pairs the exact 64-bit IEEE-754 or integer bit representation with `FloatKind` (`Int`, `Single`, `Double`), ensuring derived `PartialEq` never merges integer `0` with `s_0.0` or `d_0.0`.],
  [Encodes symbol-plus-signed-displacement addresses carrying an interned `SymId` and `SymKind` (`Glo`, `Thr`, `Ext`, `ExtThr`) for relocation-aware emission.],
  [Slices `self.cons` starting at index `1` (`crates/qbe-ir/src/ir.rs:566-573`), structurally shielding `ConId(0)` (`0xdead_dead`) from matching a legitimate integer literal of the same numeric value.],
  [Converts the slice-relative match offset back into an absolute `ConId` (`rel + 1`), preserving exact C QBE constant-table ordering and deterministic output.],
)

== Session-Scoped `EmitContext` for Multi-File Threading

Upstream C QBE stores its floating-point constant pool (`stash`), DWARF `.file` table (`file[]`), and unique basic-block label counter (`id0`) in mutable process-global variables (`emit.c`), making in-process parallel compilation impossible. `qbe-rs` encapsulates all translation-unit state inside `EmitContext` (`crates/qbe-ir/src/emit_ctx.rs:27-34`), owning `target: TargetKind`, `interner: StringInterner`, `fp_pool: Vec<FpConst>`, `dbg_files: Vec<SymId>`, `cur_dbg_file: u32`, and `bb_id_base: u32`. Every invocation of `compile_source` constructs an isolated `EmitContext`, allowing `cargo test` to compile and verify dozens of fixtures concurrently across all host cores with zero shared mutable state. `EmitContext::stash_bits` (`emit_ctx.rs:64-76`) deduplicates `(bits, size)` entries by reusing any existing constant with `size <= entry.size && entry.bits == bits`, matching C QBE's constant-pool compaction while preserving 4-, 8-, and 16-byte alignment guarantees.

= Chapter 2: Run-Length Encoded Types, Alignment & Error Contracts

Aggregate types in QBE IR permit arbitrary repetition counts such as `type :huge = { b 1073741824 }` (a 1 GiB byte array). Upstream C QBE expands fields eagerly into fixed-size `NField` arrays or loops over repetitions during ABI classification, creating an algorithmic denial-of-service vector and an arbitrary field-count ceiling. `qbe-rs` replaces flat field expansion with run-length encoding (`RLE`), checked 64-bit arithmetic, and bounded ABI inspection.

== Run-Length Encoded `Field` Complexity Proof

In `crates/qbe-ir/src/typ.rs:12-55`, each union arm stores a `Vec<Field>` where `Field { kind: FieldKind, len: u32, count: u64 }` records an element kind (`Byte`, `Half`, `Word`, `Long`, `Single`, `Double`, `Pad`, or nested `Typ(TypId)`), its byte width `len`, and its repetition count `count`. `Typ::compute_layout` (`typ.rs:72-160`) folds over raw field arms using `checked_mul` and `checked_add`, returning `ParseErrorKind::TypeSizeOverflow` on `u64` overflow without ever expanding `count` into individual elements.

#proof-box(
  "Theorem: O(|A|) Time and Space Bound for RLE Aggregate Layout",
  [For any aggregate type definition with $A$ union arms and $F_j$ syntactic field specifications in arm $j$, `Typ::compute_layout` executes in $Theta(sum_(j=1)^A F_j)$ time and allocates at most $2 sum_(j=1)^A F_j$ `Field` entries, independent of the repetition counts $c_(j,k) in [0, 2^(64)-1]$.],
  [
    Consider a single step of the inner `try_fold` in `crates/qbe-ir/src/typ.rs:95-139` processing specification `(kind, count)` at running byte offset $s$. Computing `(elem_size, elem_align)` is a constant-time match or $O(1)$ index into `types[tid]` (already laid out in topological definition order). Alignment padding $"pad" = (a - (s mod a)) mod a$ requires $O(1)$ arithmetic and appends at most one `FieldKind::Pad` entry (`len = pad, count = 1` when $"pad" <= 2^(32)-1$, or `len = 1, count = pad` otherwise). The payload byte span `"run_bytes" = "count" times.o "elem_size"` is computed via a single `u64::checked_mul`, added via `u64::checked_add`, and recorded as at most one `Field { kind, len, count }` entry. Neither padding nor payload iterates over `count`. Summing across all $F_j$ specifications in all $A$ arms yields at most $2 F_j$ vector pushes per arm and strictly $O(sum F_j)$ arithmetic operations. Furthermore, every ABI classifier (`arm64` HFA, `amd64` eightbyte, `rv64` LP64D) short-circuits immediately when `ty.size > 16` (or `> 32` for ARM64 HFA), never flattening large RLE runs.
  ],
)

#sidebar("First-Principles Intuition: The Warehouse Manifest vs. Unpacking a Billion Bricks", [
  Imagine auditing the total weight and floor space of a shipping container holding one billion identical bricks. A naive compiler unpacks every brick onto the warehouse floor and counts them one by one — exhausting gigabytes of RAM before noticing the container is far too large to fit inside a 16-byte register pair. `qbe-rs` reads the manifest line (`b 1073741824`), multiplies `1 byte * 1,073,741,824` in one CPU instruction, verifies no `u64` overflow occurred, and immediately notifies the ABI classifier that the aggregate exceeds register-passing thresholds — allocating roughly `24 bytes` for the `Field` entry instead of `1 GiB`.
])

== Validated `Align` Newtype and the `N_ALIGN = 3` Stack-Slot Invariant

C QBE represents alignments interchangeably as byte counts in some routines and base-2 exponents in others, while encoding stack-frame allocation sizes in units controlled by the compile-time constant `NAlign = 3` (`all.h`). Mixing raw byte offsets with slot indices or exponents is a classic source of silent frame corruption.

`qbe-rs` enforces dimensional safety through `Align(u8)` (`crates/qbe-ir/src/align.rs:16-60`), a `#[repr(transparent)]` wrapper storing only validated `log2(bytes)` exponents (`< 64`). Two constructors encode exact QBE semantics: `Align::from_bytes_pow2` enforces strict powers of two for `data` linkage, while `Align::from_bytes_flooring` reproduces `parsetyp()` flooring (`0` and `1` map to `Align::BYTE`, larger values floor via `bytes.ilog2()`). Stack-slot quantization is governed by `N_ALIGN = 3`:
$ "SLOT_UNIT_BYTES" &= 16 >> ("N_ALIGN" - 1) = 4 "bytes", \
  "MAX_ALLOC_BYTES" &= (2^(31) - 1) - 15. $
Both `alloc_op_for_align` (`align.rs:63-76`) and `slot_units_for_size` (`align.rs:79-91`) reject out-of-range alignments (`> 16` bytes) or oversized allocations (`>= MAX_ALLOC_BYTES`) with `CompileError::InvalidInput` rather than silently clamping or overflowing `i32`.

== Structured `CompileError` Taxonomy

Upstream C QBE terminates the entire host process via `die()`, `err()`, or `assert()` on syntax errors, type mismatches, unsupported target features, or internal invariant violations. While acceptable for a standalone single-shot CLI binary, process termination makes library embedding, fuzzing, and parallel integration testing unsafe. `qbe-rs` defines a two-tier `thiserror` hierarchy in `crates/qbe-ir/src/error.rs:7-84`:
- `CompileError::Parse { filename, line, span, kind: ParseErrorKind }` covering `19` structured parse diagnostics (`UnterminatedString`, `InvalidFloatLiteral`, `EmptyFunction`, `MissingJump`, `PhiInStartBlock`, `UnexpectedPhi`, `DuplicateLabel`, `JumpToStartBlock`, `TypeSizeOverflow`, `InvalidBlitSize`, `InvalidDbgloc`, `InvalidArity`, `InvalidDataOffset`, `ReturnInVoidFunction`, and more).
- `CompileError::Type { filename, line, message }` for static IR type mismatches detected by `qbe-parse::typecheck`.
- `CompileError::UnsupportedTargetFeature { target, feature }` for explicit target-ABI gaps (such as `extern`/`thread` on `amd64_win` or `ExtThr` on `arm64`/`rv64`).
- `CompileError::InvalidInput`, `CompileError::Io`, and `CompileError::Internal { pass, message }`.

Zero calls to `std::process::exit` exist anywhere across all six workspace crates; `qbe-cli/src/main.rs` formats `CompileError` to stderr and returns `std::process::ExitCode` cleanly.

// ============================================================================
// PART II
// ============================================================================
#part-divider(
  "II",
  "Front-End & Middle-End Passes",
  [Inside the two-stage `chumsky` (`pratt`) frontend with single-rounding IEEE-754 hex-float parsing, followed by the `43`/`38`-pass SSA optimization, liveness typestate, parallel-move cycle breaking, and loop-justification proofs.],
  (
    ("Chapter 3", "Two-Stage chumsky (pratt) Frontend & IEEE-754 Exactness"),
    ("Chapter 4", "The 43/38-Step Optimization, SSA & Register Allocation Pipeline"),
  ),
)

= Chapter 3: Two-Stage `chumsky` (`pratt`) Frontend & IEEE-754 Exactness

Parsing QBE textual SSA IR requires juggling line-oriented statements, sigil-prefixed namespaces (`$` globals, `%` temporaries, `@` labels, `:` aggregate types), C99 hexadecimal floating-point literals, and infix constant-offset expressions inside `data` declarations (accepting single-offset forms such as `$sym + 16` while rejecting chained sums like `$sym + 16 + 8`). `qbe-rs` splits the frontend into four clean, deterministic stages under `crates/qbe-parse/src/`.

#figure(
  kind: image,
  v-pipeline(
    (
      (
        "Stage 1: Lexer (lexer.rs, 1,534 LOC)",
        "lex(src, filename) -> Vec<(Token, SimpleSpan)>",
        rgb("#eff6ff"),
        rgb("#1d4ed8"),
        "single-rounding hex floats + line map",
      ),
      (
        "Stage 2: Declarative Parser (parser.rs, 708 LOC)",
        "chumsky::pratt + combinators -> ParsedModule AST",
        rgb("#f5f3ff"),
        rgb("#6d28d9"),
        "infix left-assoc '+' offset AST",
      ),
      (
        "Stage 3: IR Lowering (desugar.rs, 1,088 LOC)",
        "lower_module() -> Module { types, items }",
        rgb("#fff7ed"),
        rgb("#c2410c"),
        "RLE Typ::compute_layout + Fn arenas",
      ),
      (
        "Stage 4: Static Typecheck (typecheck.rs, 326 LOC)",
        "typecheck(&Module) -> Result<(), CompileError::Type>",
        rgb("#f0fdf4"),
        rgb("#15803d"),
        "validated target-independent IR",
      ),
    ),
    width: 215pt,
  ),
  caption: [Vertically expanded four-stage frontend pipeline in `crates/qbe-parse/src/`.],
)

== Declarative Pratt Parsing for Data Symbol Offsets

Inside `data` definitions, QBE allows a global symbol paired with a single integer byte offset (`data $ptr = { l $table + 8 }`) while rejecting non-`(Sym, Int)` sums — including chained expressions such as `$table + 8 + 16`, symbol-plus-symbol sums, and newline-split trailing `+` tokens — so each relocation entry stays unambiguous. Rather than hand-coding an imperative token-peek loop, `data_ref_parser` (`crates/qbe-parse/src/parser.rs:212-236`) uses `chumsky::pratt` with a left-associative infix `+` operator over atomic `DataRefExpr` operands.

```rust
let atom = select! {                                    // ❶
    Token::Glo(name) => DataRefExpr::Sym(name),
    Token::Int(n) => DataRefExpr::Int(n),
};
atom.pratt((infix(left(1), just(Token::Plus),           // ❷
    |lhs, _, rhs, e| match (lhs, rhs) {
        (DataRefExpr::Sym(n), DataRefExpr::Int(off)) => // ❸
            DataRefExpr::SymOff(n, off),
        _ => DataRefExpr::Invalid(e.span()),            // ❹
    }),))
    .then(just(Token::Plus).map_with(|_, e| e.span()).or_not())
    .try_map(|(expr, trailing_plus), _|                 // ❺
        match (expr, trailing_plus) {
            (DataRefExpr::Invalid(bad), _) | (_, Some(bad)) =>
                Err(Rich::custom(bad,
                    ParseErrorKind::InvalidDataOffset)),
            (valid, None) => Ok(valid),
        })
```
#code-callouts(
  [Defines the atomic operand parser matching global symbols (`Token::Glo` -> `DataRefExpr::Sym`) and integer literals (`Token::Int` -> `DataRefExpr::Int`), excluding arbitrary expressions at the leaf level (`crates/qbe-parse/src/parser.rs:216-219`).],
  [Invokes `chumsky`'s `pratt` combinator with left-associative infix addition at precedence level `1` matching `Token::Plus` without consuming statement-terminating newlines (`parser.rs:223`).],
  [Folds the sole legal operand pair `(DataRefExpr::Sym(n), DataRefExpr::Int(off))` directly into `DataRefExpr::SymOff(n, off)`, which `desugar.rs:332-336` lowers into `DataItem::SymRef { width, name, offset }`.],
  [Maps every other reduction — including chained sums like `$table + 8 + 16` (whose left operand is already `SymOff`), integer-plus-integer, or symbol-plus-symbol — to `DataRefExpr::Invalid(e.span())`, capturing the exact offending `SimpleSpan` (`parser.rs:226`).],
  [Rejects both `DataRefExpr::Invalid(bad)` and any trailing `Token::Plus` (such as `$a +\n 4` or `$a + %bad`) via `.try_map(...)` returning `Rich::custom(bad, ParseErrorKind::InvalidDataOffset)` (`parser.rs:229-235`).],
)

== Single-Rounding C99 Hexadecimal Floating-Point Exactness

QBE IR encodes exact single-precision (`s_0x...p...`) and double-precision (`d_0x...p...`) literals in C99 hexadecimal floating-point notation. A notorious pitfall when porting C's `strtof` to Rust is parsing every hex float into `f64` first and casting `as f32`. That two-step conversion suffers from *double rounding* whenever a significand with $> 24$ significant bits falls slightly above or below a halfway point of `f32`, rounds to the exact halfway point in `f64`, and then rounds a second time in the wrong direction when narrowed to `f32`.

`crates/qbe-parse/src/lexer.rs:397-405` implements dedicated `parse_hex_f32` and `parse_hex_f64` routines parameterized by exact IEEE-754 `(mant_bits, exp_bias, max_exp)` geometry (`(24, 127, 127)` for `f32`, `(53, 1023, 1023)` for `f64`) that round directly to the target format in one step using an explicit sticky bit.

#proof-box(
  "Theorem: Immunity to Double Rounding in parse_hex_f32",
  [For every valid C99 hexadecimal float string $s$, `parse_hex_f32(s)` produces the exact IEEE-754 binary32 round-to-nearest-ties-to-even value $"RN"_("f32")(v(s))$ with zero intermediate rounding error.],
  [
    Let the exact rational value of the normalized significand and binary exponent be $v = (-1)^sigma dot.c M dot.c 2^e$, where $M in [1, 2)$ is represented exactly by the parsed hexadecimal digits. `parse_hex_f32` accumulates the top $p = 24$ significant bits (or $p_s = 24 - (e_("min") - e)$ bits in the subnormal range $e < -126$), tracks the exact half-ULP guard bit $g$ immediately following the LSB, and ORs every remaining trailing bit into a single sticky bit $t in \{0, 1\}$. Under IEEE-754 round-to-nearest-ties-to-even, the significand increments iff $g = 1 and (t = 1 or "lsb" = 1)$. Because $g$ and $t$ summarize the exact infinite-precision tail of $v$ directly relative to the target `f32` ULP boundary — with no intermediate 53-bit truncation — the final bit pattern equals $"RN"_("f32")(v)$ identically for all normals, subnormals, overflows to $plus.minus infinity$, and underflows to $plus.minus 0.0$. Unit test `lex_hex_floats_single_rounding` (`lexer.rs:801`) verifies the classic double-rounding counterexample directly.
  ],
)

== Undocumented Extensions and Static Type Checking

Upstream QBE's formal IL specification omits several constructs exercised by real compilers (`cproc`, `hare`) and upstream test fixtures. `qbe-parse` faithfully lowers all of them: `extern` and `thread` symbol qualifiers (`SymKind::Ext`, `Thr`, `ExtThr`), `dbgfile` and `dbgloc` DWARF directives (validating `dbgloc` coordinates within `0..=0x1fff_ffff`), `blit` memory copies (bounded to `0..=0x0fff_ffff`), closure environment parameters (`env`), `vastart`/`vaarg` intrinsics, double-quoted raw assembly symbols (`"name"` bypassing target prefixing), opaque dark types (`type :d = align 8 { 24 }`), and `common` zero-initialized data linkage. Stage 4 (`typecheck.rs`, `326` LOC) then validates operand class compatibility, phi predecessor coverage, and return-value well-formedness prior to optimization, catching invalid IR with `CompileError::Type` before any backend pass executes.

= Chapter 4: The 43/38-Step Optimization, SSA & Register Allocation Pipeline

`crates/qbe-driver/src/pipeline.rs:19-132` executes the exact pass schedule of upstream `main.c:64-108` while replacing implicit global state mutation with explicit ownership transfers of analysis artifacts. Every pass receives only the analysis tables it reads or updates, and the Rust type system prevents stale-table reuse across invalidating transformations.

== The Vertically Expanded 43/38-Pass Per-Function Pipeline

Targets whose backend enables conditional-select if-conversion (`target.can_sel() == true`: `amd64_sysv`, `amd64_apple`, `amd64_win`) execute `43` passes per function. The three non-x86 backends (`arm64`, `arm64_apple`, and `rv64`, matching upstream QBE's `T.cansel == 0`) set `can_sel() == false`, omit the `5`-pass `ifconvert` sub-block (`pipeline.rs:82-90`), and execute `38` passes.

#figure(
  kind: image,
  u-loop(
    "Front & Middle-End (Passes 1-29)",
    (
      (
        "1-8: ABI0, Promote & Pruned SSA",
        "abi0 -> cfg/use -> promote -> ssa -> ssacheck",
        rgb("#eff6ff"),
        rgb("#1d4ed8"),
        "pruned SSA + DomInfo",
      ),
      (
        "9-16: Alias, LoadOpt & Coalesce",
        "alias -> loadopt -> use/alias -> coalesce -> check",
        rgb("#f5f3ff"),
        rgb("#6d28d9"),
        "redundant loads & slots folded",
      ),
      (
        "17-24: GVN, SimplCFG & GCM",
        "gvn -> cfg -> simplcfg -> use/dom -> gcm -> check",
        rgb("#fff7ed"),
        rgb("#c2410c"),
        "Click (1995) value numbering",
      ),
      (
        "25-29: If-Convert (if can_sel)",
        "ifconvert -> cfg -> use -> dom -> ssacheck",
        rgb("#fef2f2"),
        oreilly-red,
        "5 passes (amd64_* only)",
      ),
    ),
    "Lowering, Spill & RegAlloc (Passes 30-43)",
    (
      (
        "30-35: ABI1, Simpl & Target ISel",
        "abi1 -> simpl -> cfg/use -> isel -> fillcfg",
        rgb("#f0fdf4"),
        rgb("#15803d"),
        "target ops + addr modes",
      ),
      (
        "36-38: Liveness, Loops & Costs",
        "filllive -> fillloop -> fillcost",
        rgb("#eff6ff"),
        rgb("#1d4ed8"),
        "LiveInfo + 10^depth weights",
      ),
      (
        "39-40: Spill & Register Alloc",
        "spill(live) -> RegLiveInfo -> rega",
        rgb("#f5f3ff"),
        rgb("#6d28d9"),
        "consumes LiveInfo by value",
      ),
      (
        "41-43: Jump Simpl & Final CFG",
        "fillcfg -> simpljmp -> fillcfg",
        rgb("#f4f4f5"),
        rgb("#18181b"),
        "assert rpo[0] == start",
      ),
    ),
    bridge-label: "38/43 Split",
    right-direction: "down",
  ),
  caption: [Vertically expanded 43-pass (`amd64_*`) / 38-pass (`arm64`, `arm64_apple`, `rv64`) per-function pipeline in `crates/qbe-driver/src/pipeline.rs:40-116`.],
)

== `UseInfo` Tombstone-Then-Compact Invariant (`DR3-1`)

During `gvn` and `gcm`, `UseInfo` (`crates/qbe-ir/src/analysis.rs:41-87`) indexes phi and instruction sites by `(BlkId, PhiIdx)` and `(BlkId, InsIdx)`. Removing a redundant `Phi` mid-epoch via `Vec::remove` would shift every subsequent `PhiIdx` in that block and silently corrupt every remaining `UseSite::Phi` entry! `qbe-rs` enforces a *tombstone-then-compact* protocol (`DR3-1`): dead phis are marked by setting `phi.to = Ref::None` (preserving all `PhiIdx` handles within the epoch) and compacted via `b.phis.retain(|p| !p.is_dead())` only after the epoch closes. Crucially, `copy::phicopyref` (`crates/qbe-opt/src/copy.rs:373-433`, with the quoted `if let Some(prev)` guard at `381-406`) guards duplicate-phi detection so a live phi never aliases a previously tombstoned phi whose `to` is `Ref::None`:

```rust
let phis = &fn_.blks[bid].phis;
let p = &phis[phi_idx];
if p.is_dead() {                                         // ❶
    return Ref::None;
}
// ... single-value phi check omitted ...
if let Some(prev) = phis[..phi_idx]                      // ❷
    .iter()
    .filter(|p1| !p1.is_dead())                          // ❸
    .find(|p1| phi_eq(p1, p))                            // ❹
{
    return prev.to;                                      // ❺
}
```
#code-callouts(
  [Short-circuits immediately if the queried phi slot has already been tombstoned during the current `gvn` epoch (`crates/qbe-opt/src/copy.rs:383-385`).],
  [Scans strictly preceding phi entries in the same block (`phis[..phi_idx]`) to locate an identical earlier phi definition (`copy.c:407-411`).],
  [Enforces `DR3-1` by filtering out tombstoned entries (`!p1.is_dead()`) before checking structural equivalence, preventing a live phi from rewriting its uses to `Ref::None`.],
  [Compares incoming `(pred, arg)` pairs modulo ordering via `phi_eq` (`copy.rs:365-370`).],
  [Returns the surviving SSA temporary `prev.to` for copy propagation while leaving `Vec<Phi>` indices pinned until epoch-end compaction.],
)

== Linear Typestate Proof: `LiveInfo -> RegLiveInfo`

In C QBE, `filllive` populates `Blk.in`, `Blk.out`, `Blk.gen`, and `Blk.nlive` with pre-spill virtual temporary liveness; `spill` then mutates `Blk.in` and `Blk.out` in-place to represent post-spill register-boundary live sets, leaving `Blk.gen` and `Blk.nlive` stale on the same struct. Reading `Blk.gen` after `spill` or invoking `rega` on unspilled `LiveInfo` is a silent logic bug in C. `qbe-rs` encodes this phase boundary in the Rust type system (`crates/qbe-ir/src/analysis.rs:150-174`):

#proof-box(
  "Theorem: Compile-Time Prohibition of Pre-Spill / Post-Spill Liveness Confusion",
  [No pass in `qbe-opt` or `qbe-driver` can read `LiveInfo.gen_` or `LiveInfo.nlive` after `spill` executes, nor invoke `rega` before `spill` has transformed liveness.],
  [
    Inspect the ownership signatures in `crates/qbe-driver/src/pipeline.rs:108-113` and `crates/qbe-ir/src/analysis.rs:158-174`. `filllive` returns an owned `LiveInfo` containing `{ in_, out_, gen_, nlive }`. `spill` accepts `live: LiveInfo` *by move* (consuming ownership) and returns `Result<RegLiveInfo, CompileError>`, calling `live.into_reg_live()` which drops `gen_` and `nlive` and moves only `{ in_, out_ }` into `RegLiveInfo`. Meanwhile, `rega` accepts `reg_live: RegLiveInfo` *by move* and does not implement `From<LiveInfo>` publicly outside `into_reg_live`. By Rust's affine ownership semantics, once `live` is moved into `spill`, any subsequent access to `live.gen_` or `live.nlive` fails compilation (`E0382`), and passing `LiveInfo` directly to `rega` fails type checking (`E0308`).
  ],
)

== Unbounded Parallel-Move Lowering (`rega::pmrec`)

C QBE's `rega.c` uses a fixed stack buffer `Pmove pm[NReg]` and recursive `pmrec()` for parallel-move cycle breaking. `qbe-rs` (`pmrec` at `crates/qbe-opt/src/rega.rs:267-318`, `pmgen` at `321-330`) replaces the fixed array with an unbounded `&[Pmove]` slice and an iterative 3-color DFS (`PmStat::ToMove`, `Moving`, `Moved`) with an explicit `chain: Vec<usize>`. When a cycle is detected (`status[j] == PmStat::Moving`), every edge inside the cycle is emitted as `Op::Swap` at the *widened* register class computed by `widen_val_cls` (`rega.rs:251-265`, widening mixed `(Kw, Kl) -> Kl` and `(Ks, Kd) -> Kd` while preserving pure `Kw`/`Ks`), guaranteeing that swapping a 32-bit `w` temporary against a 64-bit `l` temporary never truncates the upper 32 bits of the 64-bit register.

== The §6 Loop Justification Matrix

Under the workspace functional-style discipline (`rust_functional_style.md`, `DEC-08`), production crates default to `itertools` and iterator combinators rather than imperative loops. Exactly *13 `while` loops* remain across all `24,596` non-test production lines (within `41,898` total LOC across `60` files under `crates/*/src/`), every one corresponding to one of *9 justified algorithmic fixed-point or reverse-cursor sites (`#1`..`#9`)* where iterator combinators would obscure termination or duplicate state:

#diag-table(
  ([Site], [Measured File & Line(s)], [Algorithmic Role & Termination Invariant]),
  (
    ([`#1`], [`qbe-opt/src/cfg.rs:108, 113, 139`], [Cooper-Harvey-Kennedy dominator intersection (`b1 != b2`, inner `rpo_id` ascent) and iterative fixed-point (`while changed`). Strictly monotonic descent on finite RPO lattice.]),
    ([`#2`], [`qbe-opt/src/live.rs:124`], [Backward dataflow liveness fixed-point (`while chg`) over finite `BitSet` join semilattice; terminates in at most $|V| times |T|$ bit insertions.]),
    ([`#3`], [`qbe-opt/src/cfg.rs:475`], [Convergent CFG simplification (`while !done`) merging single-predecessor chains and collapsing empty `jnz` diamonds; strictly decreases $|V|$ each iteration.]),
    ([`#4`], [`qbe-opt/src/ssa.rs:235`], [Iterated dominance-frontier worklist (`while let Some(b) = worklist.pop()`) for pruned SSA phi insertion; each block enters `visited_blk` at most once.]),
    ([`#5`], [`qbe-opt/src/loadopt.rs:230`], [Reverse instruction cursor (`while idx > 0`) scanning backward for dominating stores/loads with alias-interference cutoffs and recursive CFG search.]),
    ([`#6`], [`qbe-opt/src/spill.rs:346, 491`], [Reverse instruction cursor in `spill` consuming contiguous `regcpy` clusters (`i - 1` lookahead) and bare `Op::Call` barriers in lockstep.]),
    ([`#7`], [`qbe-opt/src/rega.rs:398, 481`], [Backward per-block `RMap` allocation (`doblk`) and contiguous `regcpy` cluster gathering (`dopm`) with wait-list recoloring.]),
    ([`#8`], [`qbe-opt/src/rega.rs:279`], [3-color DFS parallel-move cycle breaker (`while status[cur] == PmStat::ToMove`) over dynamic `Vec<Pmove>` inside `pmrec`; each node transitions `ToMove` to `Moving` to `Moved` once.]),
    ([`#9`], [`qbe-target/src/amd64/addr_match.rs:166`], [Additive constant-chain peeling (`adisp`: `while !r.is_none()`) folding `base + c1 + c2` via `Con::add_con` over acyclic per-block SSA `DefNode`s.]),
  ),
  col-widths: (0.45fr, 1.85fr, 3.2fr),
)

// ============================================================================
// PART III
// ============================================================================
#part-divider(
  "III",
  "Six-Target Backends & ABI Engineering",
  [Static zero-cost dispatch across six production ABI targets, upstream calling-convention bugfixes proven from first principles, algebraic AMD64 address matching, safe RV64 scratch lowering, and immutable GAS emission.],
  (
    ("Chapter 5", "Static Six-Target Dispatch & Calling Conventions"),
    ("Chapter 6", "Instruction Selection, Algebraic Address Matching & Immutable Emission"),
  ),
)

= Chapter 5: Static Six-Target Dispatch & Calling Conventions

Upstream C QBE dispatches target hooks through a global `Target T` struct populated with raw C function pointers (`T.abi0`, `T.abi1`, `T.isel`, `T.emitfn`, `T.emitfin`). `qbe-rs` replaces dynamic function pointers with a public `TargetBackend: TargetSpec` trait (`crates/qbe-target/src/backend.rs:15-44`) closed over six zero-sized backend structs (`Amd64Sysv`, `Amd64Apple`, `Amd64Win`, `Arm64Elf`, `Arm64Apple`, `Rv64Elf`) via the `Target` and `TargetKind` enums (`backend.rs:48-55`, `target_spec.rs:12-19`). `CompileSession::compile_unit` (`crates/qbe-driver/src/session.rs:117, 145-176`) dispatches through `run_function_pipeline::<Target>` over the closed `Target` enum via static `match` dispatch (zero vtable indirection), while direct library callers of `run_function_pipeline<T: TargetBackend>` may also monomorphize per concrete ZST.

#figure(
  kind: image,
  grid(
    columns: (1fr, 1fr),
    column-gutter: 8pt,
    row-gutter: 8pt,
    arch-card(title: "arm64 (ELF)", tag: "can_sel: false", status: "success")[
      AAPCS64 HFA (`<= 4` floats), `x0..x7`/`v0..v7`, `x18` ELF scratch, `:got:` / `#:tprel_hi12:` TLS.
    ],
    arch-card(title: "arm64_apple (Mach-O)", tag: "can_sel: false", status: "success")[
      Darwin AAPCS64, `_` prefix, `x18` strictly reserved, `@page`/`@tlvppage` relocations, `.balign 4`.
    ],
    arch-card(title: "amd64_sysv (ELF)", tag: "can_sel: true", status: "info")[
      System V eightbyte ABI, 6 GP + 8 XMM, `XMM15` scratch, `dark.ssa` active, `@tpoff`/`@gottpoff`/`@plt`.
    ],
    arch-card(title: "amd64_apple (Mach-O)", tag: "can_sel: true", status: "info")[
      SysV eightbyte + `_` prefix, Mach-O `__DATA,__thread_vars` TLV thunks, `dark.ssa` active.
    ],
    arch-card(title: "amd64_win (COFF/PE)", tag: "can_sel: true", status: "warning")[
      4-slot lockstep (`RCX..R9`/`XMM0..3`), `32B` shadow space, `RSI`/`RDI` callee-saved, `D-C5`/`A-F7` fixes.
    ],
    arch-card(title: "rv64 (LP64D ELF)", tag: "can_sel: false", status: "neutral")[
      38-pass pipeline, `a0..a7`/`fa0..fa7`, `A-F9` strict `>` ABI fix, safe `t6`/`ft11` slot copy (Ledger `#10`).
    ],
  ),
  caption: [Six zero-sized target backends dispatched statically via `qbe_target::Target` (`crates/qbe-target/src/backend.rs:48-69`).],
)

== ARM64 & ARM64-Apple: AAPCS64 HFA, `x18` Reservation, and `.balign 4`

Under AAPCS64, a Homogeneous Floating-point Aggregate (HFA) containing 1 to 4 identical single- or double-precision fields passes directly in consecutive `v0..v7` registers (`crates/qbe-target/src/arm64/abi.rs:159-165`), whereas non-HFA aggregates `<= 16` bytes pass in `x0..x7` and larger aggregates pass by caller-copied pointer. On Apple Silicon (`arm64_apple`), register `x18` is permanently reserved by the Darwin kernel and platform runtime. `crates/qbe-target/src/arm64/reg.rs:83` masks `R18` directly into `RGLOB = (1 << FP) | (1 << SP) | (1 << IP1) | (1 << R18)`, ensuring the register allocator never assigns `x18` to any temporary. `IP0` (`x16`) remains an allocatable caller-saved register (`ARM64_RSAVE`), whereas emitter scratch uses `IP1` (`x17`) and `V31` (`s31`/`d31`, sentinel `0x1fff_ffff`), plus `R18` (`x18`) on non-Apple ELF high-offset stores (`arm64/emit.rs:619-630`); `arm64_apple` spills `IP1` into `V31` via `fmov` so `x18` is never emitted. Furthermore, `arm64_apple` unconditionally emits `.balign 4` on functions (`crates/qbe-target/src/arm64/emit.rs:661-665`, mirroring `arm64/emit.c:561-563`), while ELF `arm64` emits `.balign N` only when an explicit `align` linkage attribute is present (`crates/qbe-ir/src/emit_ctx.rs:119-121`).

== AMD64 SysV & Apple: Eightbyte Classification and `dark.ssa`

System V AMD64 (`crates/qbe-target/src/amd64/sysv.rs`) classifies aggregates up to `16` bytes recursively into one or two 8-byte *eightbytes* (`INTEGER` vs. `SSE`), packing mixed structs such as `{ w, s }` into integer/SSE registers while passing larger aggregates (`> 16` bytes) and opaque dark types on the stack; `align > 16` structures are rejected with `CompileError::InvalidInput` (`amd64/sysv.c:473-474`, `crates/qbe-target/src/amd64/sysv.rs:128-133, 407-412, 661-666`). `RBP` and `RSP` form `RGLOB`, while `XMM15` is withheld from `NFPR = 15` (`crates/qbe-target/src/amd64/reg.rs:44`) as emitter scratch. Because SysV and Apple ABIs classify opaque *dark* types (`type :d = align 8 { 24 }`) strictly by size/alignment into memory without inspecting fields, `dark.ssa` runs cleanly on `amd64_sysv` and `amd64_apple` while upstream skips it on `arm64`, `arm64_apple`, `rv64`, and `amd64_win`.

== Windows x64 (`amd64_win`): Four-Bugfix Deconstruction (`D-C5` & `A-F7`)

Microsoft's x64 calling convention diverges sharply from System V: arguments consume four lockstep positional slots (`RCX`/`XMM0`, `RDX`/`XMM1`, `R8`/`XMM2`, `R9`/`XMM3`), callers must reserve `SHADOW_SPACE_SIZE = 32` bytes of home space (`crates/qbe-target/src/amd64/winabi.rs:12`), `RSI` and `RDI` become callee-saved (`amd64/reg.rs:52-53, 70`), and aggregates of size not in `{1, 2, 4, 8}` pass by caller copy (`type_is_by_copy`, `winabi.rs:135-137`). During porting, auditing upstream `/home/smunix/Projects/oss/c/qbe/amd64/winabi.c` and `amd64/emit.c` uncovered four real ABI and code-generation bugs that `qbe-rs` fixes cleanly:

#diag-table(
  ([Bug ID], [Upstream C QBE Defect], [qbe-rs Fix & Exact Source Location]),
  (
    ([`D-C5 #1`], [`amd64/winabi.c:60`: `num_float_returns = r.val & 2` omits `>> 1`, reporting `2` FP return regs instead of `1` to `filllive`.], [`amd64/winabi.rs:144`: `let num_flt = ((val >> 1) & 1) as u8;` restores exact `0`/`1` count (`live: 7 16`).]),
    ([`D-C5 #2`], [`amd64/winabi.c:61-65`: `else b |= BIT(XMM0)` erroneously marks `XMM0` clobbered/returned on `void` functions (`r.val == 0`).], [`amd64/winabi.rs:146-151`: independent `if num_int == 1` and `if num_flt == 1` guards return `0` mask on `void`.]),
    ([`D-C5 #3`], [`amd64/winabi.c:107`: `p[0] = popcnt(int_passed)` omits `+ env_param` despite line `101` adding `BIT(RAX)` to the live mask.], [`amd64/winabi.rs:191`: `let p0 = (int_passed.count_ones() as u8) + env_param;` keeps `p[0]` consistent with `mask`.]),
    ([`A-F7 #4`], [`amd64/emit.c` emits ELF `@plt`/`@gotpcrel`/`%fs:@tpoff` on Win64 (`clang -target x86_64-pc-windows-gnu -c` silently accepts `@plt`).], [`amd64/emit.rs:215-221, 606-612, 649-658`: rejects `SymKind != Glo` with `CompileError::UnsupportedTargetFeature`.]),
  ),
  col-widths: (0.65fr, 2.35fr, 2.5fr),
)

== RISC-V 64 LP64D Off-by-One Proof (`A-F9`, `rv64/abi.c:288`)

Under the RISC-V LP64D hardware floating-point calling convention, a struct containing one float and one integer (`{ s, w }`, requiring `c.nfp = 1` FP register and `c.ngp = 1` GP register) must be passed in `(fa_k, a_m)` whenever *at least* `c.nfp` FP registers (`nfp >= c.nfp`) and `c.ngp` GP registers (`ngp >= c.ngp`) remain free. Upstream C QBE (`rv64/abi.c:287-289`) inverted that condition with a non-strict `>=`:
`if (c->nfp >= nfp || c->ngp >= ngp) typclass(c, t, 0, gp, fp);`
When exactly one FP register (`nfp == 1`, i.e., `fa7`) or exactly one GP register (`ngp == 1`, i.e., `a7`) remained available, upstream C QBE prematurely fell back to integer-only passing, violating ABI compatibility with GCC 15.3.0! `crates/qbe-target/src/rv64/abi.rs:366` corrects this to strict `>`:

#proof-box(
  "Theorem: Soundness of Strict Inequality at the RV64 LP64D 8th-Register Boundary (A-F9)",
  [Given remaining register capacities $"nfp" in [0, 8]$ and $"ngp" in [0, 8]$, a hardware-FP struct class $c$ with $c."nfp" > 0$ fits in hardware registers if and only if $c."nfp" <= "nfp" and c."ngp" <= "ngp"$; equivalently, fallback to integer classification is required iff $c."nfp" > "nfp" or c."ngp" > "ngp"$.],
  [
    By De Morgan's Law, the logical negation of the LP64D feasibility predicate $(c."nfp" <= "nfp") and (c."ngp" <= "ngp")$ is $(c."nfp" > "nfp") or (c."ngp" > "ngp")$. Consider the boundary case where 7 prior FP arguments leave $"nfp" = 1$ (`fa7`) and an 8th argument is `struct { float f; int i; }` (`c.nfp = 1, c.ngp = 1` with $"ngp" >= 1$). Because $1 <= 1$ and $1 <= "ngp"$, LP64D mandates passing `f` in `fa7` and `i` in the next free GP register. Upstream's `>=` triggered fallback (`1 >= 1` is true), packing both fields into a GP register and breaking C interop. Replacing `>=` with strict `>` in `crates/qbe-target/src/rv64/abi.rs:366` guarantees `c.nfp <= nfp` and `c.ngp <= ngp` post-guard, verified end-to-end against `riscv64-unknown-linux-gnu-gcc` (`-O2`) under `qemu-riscv64` across all three boundary fixtures in `tests/extensions/`.
  ],
)

= Chapter 6: Instruction Selection, Algebraic Address Matching & Immutable Emission

Backend instruction selection translates normalized SSA IR into target-legal instructions while folding addressing modes and preserving strict immutability during GAS emission.

== Transparent Algebraic AMD64 Address Matcher (`amd64/addr_match.rs`)

Upstream C QBE (`amd64/isel.c:658-877`) matches x86-64 SIB addressing modes (`disp(base, index, scale)`) using an opaque bytecode table generated by a separate helper (`mgen`). `qbe-rs` replaces that bytecode interpreter with a transparent, purely algebraic `242`-line matcher in `crates/qbe-target/src/amd64/addr_match.rs`:

```rust
let matched = match_pobis(r, defs, fn_)                  // ❶
    .or_else(|| match_pobi1(r, defs)                     // ❷
        .map(|(o, b, i)| (o, b, i, Ref::None)))
    .or_else(|| match_pbis(r, defs, fn_)                 // ❸
        .map(|(b, i, s)| (Ref::None, b, i, s)))
    .or_else(|| match_pois(r, defs, fn_)                 // ❹
        .map(|(o, i, s)| (o, Ref::None, i, s)))
    .or_else(|| match_pbi1(r, defs)                      // ❺
        .map(|(b, i)| (Ref::None, b, i, Ref::None)));
```
#code-callouts(
  [Matches the richest four-component SIB form `offset + base + index * scale` (`scale in {1, 2, 4, 8}`) across all commutative `Add`/`Mul` operand permutations (`addr_match.rs:131-156`).],
  [Matches three-component unscaled indexed addressing `offset + base + index` (`scale = 1`).],
  [Matches zero-displacement scaled indexing `base + index * scale`.],
  [Matches baseless displacement plus scaled index `offset + index * scale`.],
  [Matches simple two-register base-plus-index addressing `base + index`; `build_def_table` (`addr_match.rs:15-28`) deliberately keeps `Op::Shl` opaque to preserve exact C QBE instruction-selection parity.],
)

After pattern matching, `adisp` (`addr_match.rs:158-179`, §6 Loop Justification `#9`) iteratively peels additive constant chains (`base + c1 + c2`) via `Con::add_con`, folding scaled index displacements (`scale * c`) into `Addr.offset` and swapping stack-slot operands into `Addr.base` (`addr_match.rs:224-239`) so x86-64 never places a frame slot in the scaled index field.

== RV64 Safe `t6`/`ft11` Stack-Slot `Op::Copy` Lowering (Ledger `#10`)

A severe upstream failure surfaces on large RISC-V functions (`_slow.qbe` aborts C QBE with `SIGABRT: rv64/emit.c: dying: unimplemented`). When `rega` emits an `Op::Copy` targeting a stack slot (`Ref::Slot`) from another slot or constant, naive lowering fails — and staging through integer scratch `t6` risks clobbering `t6` when `fixmem` materializes an out-of-range 12-bit destination offset (`li t6, off; add t6, fp, t6`).

`crates/qbe-target/src/rv64/emit.rs:525-604` resolves this by splitting scratch allocation across register banks and offset bounds: in-range integer copies load into `t6` and store via `emit_slot_store_from_reg`, whereas both floating-point copies and out-of-range integer slot-to-slot or constant-to-slot copies (`!dst_in_range`, `rv64/emit.rs:549-564, 572-580`) stage through *`ft11`* (`FT11`) so `fixmem` on `t6` never clobbers the value. As verified in Chapter 8, `_slow.qbe` compiles for `rv64` in `0.1189s` median (`36,100` instructions, `0` crashes).

== Immutable `&Fn` GAS Emission and the Six-Target TLS / `extern` Matrix

Unlike C QBE's `emitfn(Fn *fn, FILE *f)`, which mutates block link fields (`fn->rpo[n]->link`) and instruction operands in-place during emission, `TargetBackend::emit_fn(&self, fn_: &Fn, cfg: &CfgInfo, emit_ctx: &mut EmitContext, out: &mut dyn Write)` (`crates/qbe-target/src/backend.rs:34-40`) takes an *immutable* `&Fn`. Any temporary operand rewrite during `fixmem` or `emitins` operates on a local stack copy of `Ins`, guaranteeing that emitting a function twice or inspecting IR after emission observes identical data.

#block(breakable: false)[
  #diag-table(
    ([Target], [Global (`Glo`)], [Extern (`Ext`)], [Local TLS (`Thr`)], [Extern TLS (`ExtThr`)]),
    (
      ([`arm64`], [`adrp` + `#:lo12:`], [`adrp` + `:got:` \ / `:got_lo12:`], [`mrs tpidr_el0` + `#:tprel_hi12:` / `lo12_nc:`], [`Err(UTF)` \ (`arm64/emit.rs:408`)]),
      ([`arm64_apple`], [`adrp @page` + `@pageoff`], [`@gotpage` + `@gotpageoff`], [`@tlvppage` + `@tlvppageoff` TLV call], [`@tlvppage` + `@tlvppageoff` TLV call]),
      ([`amd64_sysv`], [`sym(%rip)`], [`sym@gotpcrel(%rip)` / `@plt`], [`%fs:sym@tpoff` / `leaq @tpoff`], [`addq sym@gottpoff(%rip)` (`offset == 0`)]),
      ([`amd64_apple`], [`_sym(%rip)`], [`_sym@gotpcrel(%rip)`], [`__DATA,__thread_vars` TLV thunk], [`__DATA,__thread_vars` TLV thunk]),
      ([`amd64_win`], [`sym(%rip)`], [`Err(UTF)` (`A-F7`)], [`Err(UTF)` (`A-F7`)], [`Err(UTF)` (`A-F7`)]),
      ([`rv64`], [`lla`], [`lga` (`off == 0`, else `Err(UTF)`)], [`%tprel_hi` + `add tp, %tprel_add` + `%tprel_lo`], [`Err(UTF)` \ (`rv64/emit.rs:254`)]),
    ),
    col-widths: (0.95fr, 0.95fr, 1.2fr, 1.35fr, 1.35fr),
  )
  #v(2pt)
  #text(size: 8.2pt, style: "italic", fill: oreilly-muted)[Note: `UTF` abbreviates `CompileError::UnsupportedTargetFeature`.]
]

// ============================================================================
// PART IV
// ============================================================================
#part-divider(
  "IV",
  "Verification, Performance & Upstream References",
  [Differential verification against upstream C QBE across native execution, cross-architecture QEMU, and multi-target `clang` assembly, followed by live empirical `W6-1` latency, code-size, and memory telemetry.],
  (
    ("Chapter 7", "Differential Verification & Error-Surface Classification"),
    ("Chapter 8", "Empirical Performance & Code-Size Telemetry"),
  ),
)

= Chapter 7: Differential Verification & Error-Surface Classification

Compiler correctness cannot rest on unit tests alone: a single misencoded relocation, inverted branch condition, or clobbered callee-saved register manifests only when compiled assembly is assembled, linked against C drivers, and executed. `qbe-rs` verifies all six backends through a parallel, race-free `tempfile` integration harness under `tests/integration/` (`common.rs`, `oracle.rs`, `native_host.rs`, `cross_qemu.rs`, `clang_targets.rs`, `extensions.rs`, `negative.rs`) auto-discovered via thin shims in `crates/qbe-cli/tests/`.

== Exact `tools/test.sh` Oracle Semantics (`DR-03`)

Upstream's `/home/smunix/Projects/oss/c/qbe/tools/test.sh` embeds subtle extraction rules (`lines 155-156, 192-197, 205-214`) that naive test harnesses break:
+ *Trailing `#` stripping (`tools/test.sh:155-156`)*: Fixture comments use `# ` prefixes, except blank lines inside `# >>> output` blocks (notably `mandel.ssa`) that carry a bare `#` with no trailing space; stripping `# ` then trailing `#$` matches upstream byte-for-byte.
+ *Driverless fixtures (`tools/test.sh:192-197`)*: Out of `59` active upstream fixtures, `47` embed a `# >>> driver` C harness while `12` define `export function w $main` directly and link without a C file (`if !driver.is_empty()`).
+ *Output vs. Exit-Code Oracle (`tools/test.sh:205-214`)*: When `# >>> output` is non-empty, stdout (with `\r` stripped) must diff identically against expected output (notably `puts10.ssa` returns non-zero from `main` while matching stdout); when `# >>> output` is empty, the executable must return exit code `0`.
+ *Dynamic Cross-Linking (`A-F2`)*: Cross-compiled `amd64_sysv` and `rv64` binaries link dynamically against Nix `pkgsCross` toolchains and execute under `qemu-x86_64` / `qemu-riscv64` without `-static` or `QEMU_LD_PREFIX` hacks.

== Six-Target Differential Verification Summary

Every upstream fixture (`77` upstream QBE fixtures, plus `LICENSE`, `78` files total in `tests/fixtures/qbe/`, yielding `59`/`58`/`56` active targets per `# skip` headers), `11` extension fixtures (`tests/extensions/`), and `23` negative fixtures (`tests/negative/`) pass hermetically inside `nix flake check`, which executes `152/152` tests (`148` in `unit-and-native` including `bench_slow_qbe_latency_all_targets`, plus `2` in `cross-amd64` and `2` in `cross-rv64`). Two additional host-side checks require the external upstream C QBE checkout (`QBE_UPSTREAM_DIR`) — `drop_in_upstream_tools_test_sh_smoke` (`tests/integration/native_host.rs:274-275`) and `bench_arm64_asm_instruction_count_parity` (`tests/integration/perf_and_size.rs:521-666`) — and are explicitly excluded from the Nix sandbox via `--skip` in `flake.nix:127` and verified directly on the host:

#diag-table(
  ([Verification Suite], [Scope & Execution Context], [Observed Result & Oracle]),
  (
    ([Native Host (`native_host.rs`)], [Hermetic Nix: `arm64` (`58/58`, `dark.ssa` skipped)], [PASS (`58/58`): compiled, linked with `gcc`, executed natively on `aarch64-linux`.]),
    ([QEMU Cross-Arch (`cross_qemu.rs`)], [Hermetic Nix: `amd64_sysv` (`59/59`), `rv64` (`58/58 + 3` LP64D)], [PASS: `3.07s` (`cross-amd64`), `0.72s` (`cross-rv64`) via Nix `pkgsCross` + `qemu-user`; RV64 LP64D drivers compiled at `-O2` (`cross_qemu.rs:303,307,356`).]),
    ([Apple / Win64 (`clang_targets.rs`)], [Hermetic Nix: `amd64_apple` (`59`), `arm64_apple` (`58`), `amd64_win` (`56`)], [PASS: `clang` object assembly + `hi_off_store` `x18` probe + Win64 `-dL` `live: 7 16`.]),
    ([Extensions (`extensions.rs`)], [Hermetic Nix: `11/11` fixtures (`tests/extensions/`)], [PASS: RLE `1 GiB` type & `alloc1`/`alloc2` (6 targets), `extern`/`thread` order (`amd64_sysv`/`amd64_apple`/`arm64_apple`), `dbgfile`/`dbgloc`, `.comm`, quoted globals, multifile FP pool, RV64 LP64D asm & host run (C99 hex floats in `lexer.rs:801` & `_slow.qbe`).]),
    ([Negative Parity (`negative.rs`)], [Hermetic Nix: `23/23` invalid IR & unsupported features], [PASS: structured `Err(CompileError)` with zero panics (`3` `Type` + Win64 `SExt` `UnsupportedTargetFeature`).]),
    ([Drop-In Upstream (`tools/test.sh`)], [Host-side only (`--skip` in `flake.nix:127`; needs `QBE_UPSTREAM_DIR`)], [PASS (`All is fine!`): `arm64` via `bin=./result/bin/qbe`; upstream shell harness passes verbatim; `/tmp/qbe.zzzz*` cleaned.]),
  ),
  col-widths: (1.5fr, 1.85fr, 2.35fr),
)

== C QBE Error-Surface Classification

Directly auditing `/home/smunix/Projects/oss/c/qbe` (`37` `.c`/`.h` files excluding `test/`, `tools/`, and `minic/`) yields *`74` `die()` call sites* across `18` files (excluding `all.h:9`'s macro definition), *`86` `err()` call sites* across `13` files (excluding `all.h:543`'s declaration and `parse.c:177`'s definition; `main.c` has `0` `err()` calls), and *`230` `assert()` call sites* across `29` files (`231` including `rega.c:5`'s `#define assert(x)` macro definition). Every category maps cleanly to a non-aborting Rust contract:

#diag-table(
  ([C QBE Mechanism], [Measured Sites], [Failure Class], [qbe-rs Replacement & Guarantee]),
  (
    ([`err(...)`], [`86` calls (`13` files)], [User syntax, type, or alignment errors], [`Result<_, CompileError::Parse | Type | InvalidInput>` with source filename, line, and byte `span`.]),
    ([`die(...)`], [`74` calls (`18` files)], [Unsupported target features, OOM/limits, unimplemented paths], [`CompileError::UnsupportedTargetFeature`, `InvalidInput`, or `Internal { pass, message }`; RV64 slot-copy `die()` fixed outright.]),
    ([`assert(...)`], [`230` calls (`29` files)], [Internal CFG, SSA, liveness, or regalloc invariants], [Eliminated via typestate (`LiveInfo` to `RegLiveInfo`, `Align`, `IndexVec`), or returned as `CompileError::Internal`.]),
    ([`exit(...)`], [CLI & error traps], [Abrupt process termination], [Zero `std::process::exit` across all 6 workspace crates; `qbe-cli/src/main.rs` returns `std::process::ExitCode` cleanly.]),
  ),
  col-widths: (0.82fr, 0.90fr, 1.43fr, 2.55fr),
)

= Chapter 8: Empirical Performance & Code-Size Telemetry

All performance and code-size measurements in this chapter were captured live during Task `W6-1` (`tests/integration/perf_and_size.rs:443-666`) on an exclusive, idle `aarch64-linux` host CPU (`PERF_FIXES: none`). Reference C QBE baselines were compiled out-of-tree at `-O2` into a `tempfile::tempdir()` without modifying `/home/smunix/Projects/oss/c/qbe`. Each `_slow.qbe` measurement ran `3` iterations per target across all `6` `TargetKind::ALL` variants while asserting byte-identical determinism across all three runs.

== `_slow.qbe` Compilation Latency Across All Six Targets

The stress fixture `tests/fixtures/qbe/_slow.qbe` contains `35,762` lines of SSA IR across `105` functions, heavily exercising GVN, GCM, liveness bitsets, spilling, and register allocation. `bench_slow_qbe_latency_all_targets` (`tests/integration/perf_and_size.rs:443-519`) records in-process release and debug timings alongside same-machine C QBE `-O2` subprocess timings:

#diag-table(
  ([Target], [qbe-rs Rel. (min / med / max)], [Budget], [C QBE `-O2`], [Ratio (Lat / Insn)], [Debug Med.], [Emitted Insns / Bytes]),
  (
    ([`amd64_sysv`], [`0.1044` / `0.1083` / `0.1112s`], [`<= 0.229s`], [`0.0484s`], [`2.24x` / `1.011x`], [`1.3938s`], [`15,385` / `373,880 B`]),
    ([`amd64_apple`], [`0.1042` / `0.1091` / `0.1095s`], [`<= 0.229s`], [`0.0474s`], [`2.30x` / `1.011x`], [`1.3571s`], [`15,385` / `365,031 B`]),
    ([`amd64_win`], [`0.1073` / `0.1091` / `0.1096s`], [`<= 0.229s`], [`0.0493s`], [`2.21x` / `1.006x`], [`1.3981s`], [`16,233` / `373,720 B`]),
    ([`arm64`], [`0.1261` / `0.1263` / `0.1281s`], [`<= 0.406s`], [`0.0840s`], [`1.50x` / `1.006x`], [`1.8844s`], [`41,244` / `717,658 B`]),
    ([`arm64_apple`], [`0.1301` / `0.1318` / `0.1385s`], [`<= 0.406s`], [`0.0815s`], [`1.62x` / `1.006x`], [`1.8700s`], [`41,280` / `721,051 B`]),
    ([`rv64`], [`0.1179` / `0.1189` / `0.1198s`], [`<= 2.000s`], [`SIGABRT`], [`N/A` (0 crashes)], [`1.6952s`], [`36,100` / `580,870 B`]),
  ),
  col-widths: (0.85fr, 1.35fr, 0.72fr, 0.72fr, 0.95fr, 0.75fr, 1.15fr),
)

#callout(
  title: "INTERPRETING THE 1.50x-2.30x LATENCY RATIO & RV64 RESILIENCE",
  kind: "success",
  [
    In release mode, `qbe-rs` compiles `35,762` lines of IR in `108-132 ms` (roughly `270,000-330,000` IR lines per second on one core), beating every latency cap by `2.1x-16.8x`. The modest `1.50x-2.30x` constant factor over C QBE `-O2` buys bounds-checked arenas, full `chumsky` parsing, static `typecheck()`, single-rounding hex floats, and zero unsafe pointer aliasing. In unoptimized debug builds, all six targets complete in `1.36-1.88s` (`<= 10.0s` cap) with zero stack overflows. On `rv64`, C QBE aborts with `SIGABRT: rv64/emit.c: dying: unimplemented`, whereas `qbe-rs` finishes cleanly in `0.1189s` via Ledger `#10`'s `t6`/`ft11` lowering.
  ],
)

== `arm64` 58-Fixture Assembly Instruction-Count Parity

`bench_arm64_asm_instruction_count_parity` (`tests/integration/perf_and_size.rs:521-666`) compiles all `58` active `arm64` upstream fixtures (`dark.ssa` skipped) through both `qbe-rs` and out-of-tree C QBE `-O2` and counts emitted machine instructions (excluding directives, labels, and comments):

#diag-table(
  ([Fixture / Aggregate], [qbe-rs Insns], [C QBE `-O2`], [Ratio (`qbe-rs / C`)], [Parity Status & Notes]),
  (
    ([*Aggregate (58 fixtures)*], [*`4,502`*], [*`4,498`*], [*`1.0009x`*], [PASS (cap `<= 1.15x`); `+4` insns across 58 programs.]),
    ([`queen.ssa` (Max)], [`223`], [`219`], [`1.0183x`], [PASS (cap `<= 1.35x`); sole fixture above `1.0000x`.]),
    ([`vararg2.ssa`], [`1,369`], [`1,369`], [`1.0000x`], [Exact instruction-count parity.]),
    ([`vararg1.ssa`], [`139`], [`139`], [`1.0000x`], [Exact instruction-count parity.]),
    ([`tls.ssa`], [`107`], [`107`], [`1.0000x`], [Exact instruction-count parity.]),
    ([`sum.ssa`], [`18`], [`18`], [`1.0000x`], [Exact instruction-count parity.]),
    ([*Summary Distribution*], [Min `1.0000x`], [Median `1.0000x`], [Max `1.0183x`], [`57/58` fixtures match C QBE instruction count identically.]),
  ),
  col-widths: (1.4fr, 0.8fr, 0.85fr, 0.95fr, 1.8fr),
)

== Peak Resident Memory on `1 GiB` RLE Aggregates (`VmHWM`)

To empirically confirm Chapter 2's $O(|A|)$ RLE complexity theorem, `ext_large_rle_type_compiles_all_targets_within_rss_budget_and_runs` (`tests/integration/extensions.rs:727-800`) compiles `tests/extensions/large_rle_type.ssa` (declaring a `1 GiB` byte-array aggregate) across all six targets and measures Linux `/proc/self/status` `VmHWM` (peak high-water-mark resident set size, capturing even short-lived allocations freed before return). Across all six targets combined, the monotonic `VmHWM` delta is *`2,224 KiB`* (`2.17 MiB`), sitting nearly `30x` beneath the `64 MiB` budget and `470x` smaller than the `1 GiB` aggregate it lays out.

= References

#v(4pt)
#bib-item("CarbonneauxQBE", "Quentin Carbonneaux", "QBE — Compiler Backend (Source Repository and IL Specification)", "c9x.me", "2015–2026", url: "https://c9x.me/compile/")
#v(4pt)
#bib-item("Braun2013", "Matthias Braun, Sebastian Buchwald, Sebastian Hack, Roland Leißa, Christoph Mallon, Andreas Zwinkau", "Simple and Efficient Construction of Static Single Assignment Form", "Compiler Construction (CC), Springer LNCS 7791", "2013", url: "https://doi.org/10.1007/978-3-642-37051-9_6")
#v(4pt)
#bib-item("BraunHackRegAlloc2009", "Matthias Braun, Sebastian Hack", "Register Spilling and Live-Range Splitting for SSA-Form Programs", "Compiler Construction (CC), Springer LNCS 5501", "2009", url: "https://doi.org/10.1007/978-3-642-00722-4_13")
#v(4pt)
#bib-item("Click1995", "Cliff Click", "Global Code Motion / Global Value Numbering", "ACM SIGPLAN PLDI", "1995", url: "https://doi.org/10.1145/207110.207154")
#v(4pt)
#bib-item("CHK2001", "Keith D. Cooper, Timothy J. Harvey, Ken Kennedy", "A Simple, Fast Dominance Algorithm", "Software Practice & Experience", "2001", url: "https://www.cs.rice.edu/~keith/EMBED/dom.pdf")
#v(4pt)
#bib-item("RISCVpsABI", "RISC-V International", "RISC-V Calling Convention and ELF psABI Specification (LP64D)", "RISC-V Technical Specifications", "2024", url: "https://github.com/riscv-non-isa/riscv-elf-psabi-doc")
#v(4pt)
#bib-item("AAPCS64", "Arm Limited", "Procedure Call Standard for the Arm 64-bit Architecture (AAPCS64)", "Arm Architecture Reference Documentation", "2024", url: "https://github.com/ARM-software/abi-aa")
#v(4pt)
#bib-item("SysVAMD64", "H. J. Lu, Michael Matz, Milind Girkar, Jan Hubička, Andreas Jaeger, Mark Mitchell", "System V Application Binary Interface — AMD64 Architecture Processor Supplement", "x86-64 psABI", "2024", url: "https://gitlab.com/x86-psABIs/x86-64-ABI")
#v(4pt)
#bib-item("Win64ABI", "Microsoft Corporation", "x64 Calling Convention and Software Conventions", "Microsoft Learn Documentation", "2024", url: "https://learn.microsoft.com/en-us/cpp/build/x64-calling-convention")
#v(4pt)
#bib-item("Marlow2013", "Simon Marlow", "Parallel and Concurrent Programming in Haskell: Techniques for Multicore and Multithreaded Programming", "O'Reilly Media", "2013", url: "https://www.oreilly.com/library/view/parallel-and-concurrent/9781449335939/")
