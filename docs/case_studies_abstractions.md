# Case Studies: How QME's Type-System Abstractions Compile to Native Speed (`#![forbid(unsafe_code)]`)

Most discussions of dependent types, ownership modes, and refinement types frame them purely as *safety taxes*—extra annotations you pay at compile time to stop bugs. In QME, those same static proofs double as **sound compiler optimization facts** that eliminate bounds checks, heap churn, and value-move overhead in generated `#![forbid(unsafe_code)]` Rust.

These two end-to-end case studies document concrete optimizations applied to QME's CLBG benchmark kernels (`examples/clbg_spectral_norm.qme` and `examples/clbg_binary_trees_arena.qme`) measured head-to-head against verbatim C (`-O3 -march=native`) from [`anomalyco/blood-benchmarks`](https://github.com/anomalyco/blood-benchmarks) on identical hardware (`Intel(R) Xeon(R) CPU @ 2.30GHz`, `rustc 1.100.0`, `gcc 13.3.0`, 3-round paired ABBA after warmup).

---

## Summary Scorecard (Before vs. After Abstraction-Driven Codegen, `ADR-029`)

| Benchmark (`blood-benchmarks` C `-O3 -march=native`) | v0.1 Launch | After `ADR-029` | Speedup | Exact Parity |
| --- | ---: | ---: | ---: | --- |
| **`spectral-norm` (`N = 2,500`)** | `471.75 ms` (`1.171×` C) | **`419.72 ms` (`1.034×` C)** (`C = 406.00 ms`) | **1.12× faster** | `1.274224153` (exact 9 digits) |
| **`binary-trees-arena` (`N = 16`)** | `145.89 ms` (`2.724×` C) | **`73.65 ms` (`1.417×` C)** (`C = 51.98 ms`) | **1.98× faster** | `14985902` (exact node sum) |
| **`nbody` (`N = 5,000,000`)** | `391.65 ms` (`0.733×` C) | **`429.65 ms` (`0.824×` C)** (`C = 521.20 ms`) | parity | `-0.169083134` (exact 9 digits) |
| **`fannkuch-redux` (`N = 10`)** | `345.09 ms` (`0.953×` C) | **`339.68 ms` (`0.955×` C)** (`C = 355.65 ms`) | parity | `Pfannkuchen(10) = 38` (exact) |

*(Every generated `.rs` module retains `#![forbid(unsafe_code)]`; zero `unsafe` blocks were added to any kernel or backend pass.)*

---

## Case Study 1: `spectral-norm` — Dependent Lengths & `Nat` Refinements (`1.171×` → `1.034×` C)

### Why Perceus Buffer Reuse Was *Not* the Bottleneck
[`examples/clbg_spectral_norm.qme`](../examples/clbg_spectral_norm.qme) already allocated its three scratch vectors (`u`, `v`, `tmp: unique Array<Float, n>`) once before the 10-iteration power loop—there were **zero** heap allocations inside the `O(n²)` inner loop (`250,000,000` iterations at `N = 2,500`).

Inspecting the Rust emitted at v0.1 revealed three subtle ways the code generator was **throwing away proofs the QME type checker had already discharged**:

1. **Erased Dependent Array Length `Array<Float, n>`:** QME's type checker already knew `u.len() == n` and `out.len() == n`, but codegen erased `n` and emitted `(n: i64, u: &[f64], mut dst: Vec<f64>)` with `u[(j) as usize]`. LLVM saw an unrelated `n` and `u.len()`, forcing per-iteration slice bounds checks in the inner loop.
2. **Signed `i64` Division `/ 2`:** `eval_a(i: Int, j: Int)` computed `(ij * (ij + 1)) / 2` over signed `i64`, forcing signed-division fixup instructions instead of a single shift.
3. **Owned `Vec<f64>` Value Moves:** Returning `out: unique Array<Float, n>` moved a 24-byte `Vec` by value on every matrix-vector call instead of mutating a `&mut [f64]` slice in place.

### Abstractions Wired Into Codegen (`crates/qme-core/src/codegen_rust.rs`)
- **Dependent-length safe reslicing (`Array<T, n>`):** When a function parameter `arr: Array<T, n>` is indexed by an immutable integer parameter `n`, codegen emits a single safe slice clamp at function entry (`let __qme_len_n = n.max(0) as usize; let u = &u[..__qme_len_n]; let dst = &mut dst[..__qme_len_n];`) and binds `for i in 0..n` to the exact same `__qme_len_n` SSA bound with direct `usize` indexing (`u[__qme_u_1]`, `dst[__qme_u_0]`).
- **`unique` pass-through `&mut [T]` lowering (`compute_inplace_array_fns`):** Functions whose sole returned value is a non-resized `unique Array<T, _>` parameter emit an internal `#[inline] fn __qme_inplace_*(..., dst: &mut [T])` plus a 2-line ABI-preserving `pub fn` wrapper.
- **Refinement-guided strength reduction (`Nat`):** Refining `eval_a(i: Nat, j: Nat)` lets `qme-smt` prove `ij * (ij + 1) >= 0`, so codegen soundly lowers `/ 2` → `>> 1_u32` (while strictly leaving signed `Int / 2` untouched).

### Emitted Rust (100% `#![forbid(unsafe_code)]`)
```rust
pub fn eval_a(i: i64, j: i64) -> f64 {
    let ij: i64 = (i) + (j);
    let denom: i64 = (((ij * (ij + 1_i64)) >> 1_u32) + i) + 1_i64;
    return 1.0_f64 / (denom as f64);
}

#[inline]
fn __qme_inplace_eval_a_times_u(n: i64, u: &[f64], dst: &mut [f64]) {
    let __qme_len_n: usize = (n).max(0_i64) as usize;
    let u: &[f64] = &u[..__qme_len_n];
    let dst: &mut [f64] = &mut dst[..__qme_len_n];
    for __qme_u_0 in (0_usize)..(__qme_len_n) {
        let i: i64 = __qme_u_0 as i64;
        let mut sum: f64 = 0.0_f64;
        for __qme_u_1 in (0_usize)..(__qme_len_n) {
            let j: i64 = __qme_u_1 as i64;
            sum = sum + (eval_a(i, j) * u[__qme_u_1]);
        }
        dst[__qme_u_0] = sum;
    }
    return;
}
```

### Disassembly Verification & Honest Remaining Gap
`objdump -d` on the compiled `-C opt-level=3 -C target-cpu=native` binary confirms **zero bounds checks**, **`sar $1, %r14`** (no signed-division fixups), and a **4× unrolled** inner loop (`vcvtsi2sd` + `vdivsd` + `vmulsd` + `vaddsd`). The remaining **`3.4%` (`13.7 ms`)** vs. `gcc -O3 -march=native` comes strictly from GCC's default fused multiply-add contraction (`vfmadd231sd`) versus Rust/QME's strict IEEE-754 non-contracted `vmulsd` + `vaddsd`.

---

## Case Study 2: `binary-trees-arena` — Automatic Perceus Local-Slab Reuse & POD `Copy` Layout (`2.724×` → `1.417×` C)

### Why v0.1 Was `2.724×` Slower Than `c_arena.c`
Inspection of `blood-benchmarks`'s `c_arena.c` revealed two concrete advantages over v0.1's `clbg_binary_trees_arena.qme`:
1. **Per-tree heap allocation + 24-byte `Vec` recursive moves:** `build_and_check_tree(d)` ran `5,461` times at `N = 16`, allocating/freeing a fresh `Vec<i64>` each iteration while `make_tree_into(mut a: Vec<i64>, ...) -> Vec<i64>` moved a 24-byte `(ptr, len, cap)` `Vec` in and out across ~15 million recursive calls.
2. **Double node cache footprint (`16 B/node` vs `8 B/node`):** `c_arena.c` defines `struct { uint32_t left; uint32_t right; }` (`_Static_assert(sizeof(Node) == 8)`), whereas v0.1 stored interleaved `i64` pairs (`16 B/node`), doubling L2/L3 traffic and emitting two bounds checks per node instead of one.

### Step A — Automatic Perceus FBIP Local-Slab Hoisting (Zero Source Changes!)
Because `arena` in `build_and_check_tree` is declared `unique` and statically proven non-escaping (`block_var_is_local_slice` in `codegen_rust.rs`):
1. `compute_inplace_array_fns` lowers `make_tree_into` to `fn __qme_inplace_make_tree_into(a: &mut [T], ...)` with a direct sibling tail call on the right subtree.
2. `compute_reuse_slab_fns` emits `fn __qme_reuse_build_and_check_tree(depth: i64, __qme_slab: &mut Vec<T>) -> i64`, which grows `__qme_slab` at most once (on the initial `stretch_depth = max_depth + 1` tree!) and reuses `&mut __qme_slab[..len]` across every subsequent depth-sweep iteration—while **always calling `.fill(__qme_rinit)`** so stale data from a prior iteration can never leak (verified by an adversarial execution test in `codegen_rust::tests::perceus_local_slab_reuse_and_pod_copy_struct_soundness`).
3. **Measured impact with ZERO `.qme` edits:** `145.89 ms` → **`92.00 ms`** (`1.837×` C) — and **`0.633×` (`1.58×` faster!) than the equivalent hand-written safe Rust `Vec<i64>` baseline** (`195.06 ms` vs `123.43 ms` in `native_codegen_bench.rs`)!

### Step B — Exact 8-Byte `TreeNode { left: U32, right: U32 }` + POD `Copy` Struct Derivation + `qme-smt`
Adding fixed-point POD `Copy` struct derivation (`compute_copy_structs` → `#[derive(Debug, Clone, Copy, PartialEq)]`) and updating [`examples/clbg_binary_trees_arena.qme`](../examples/clbg_binary_trees_arena.qme) to match `c_arena.c`'s exact 8-byte `Node { left: U32, right: U32 }`:
- **Live SMT safety win:** When first written with signed `depth: Int`, `qme-smt` immediately failed closed (`E-Type-Mismatch`: `id + (1 << depth)` could underflow `U32`). Refining `depth: Nat` discharged all `4` SMT obligations cleanly.
- **Measured impact:** **`73.65 ms`** vs. `c_arena.c` `51.98 ms` (**`1.417×` C**, **`1.98×` faster than v0.1**), with **zero** per-tree `malloc`/`free` calls and `#![forbid(unsafe_code)]`.
- **Honest accounting of the remaining `~21 ms`:** Profiling (`build = 36.7 ms`, `check = 31.4 ms`, `.fill` = `0.13 ms`) confirms the remaining delta against C is purely safe Rust's per-node slice bounds checks across ~15 million recursive tree visits (`a[id]` in `make_tree_into` and `check_tree`), which QME intentionally retains under `#![forbid(unsafe_code)]` until subtree-window slice proofs (`split_at_mut`) are added.

---

## Reproducing Locally
```bash
# Verify static checks, SMT discharges, Grade-0 erasure equivalence, and TS Semantic Zoom
cargo run -q -p qme-harness -- check examples/clbg_spectral_norm.qme --eval --zoom
cargo run -q -p qme-harness -- check examples/clbg_binary_trees_arena.qme --eval --zoom

# Inspect the generated #![forbid(unsafe_code)] Rust for both kernels
cargo run -q -p qme-harness -- build examples/clbg_spectral_norm.qme --backend rust --entry demo_spectral_norm_20 --emit-rust target/sn.rs -o target/sn_bin
cargo run -q -p qme-harness -- build examples/clbg_binary_trees_arena.qme --backend rust --entry demo_binary_trees_6 --emit-rust target/bt.rs -o target/bt_bin

# Run soundness & paired ABBA Rust-vs-QME benchmarks
cargo test --release -p qme-core --lib codegen_rust
cargo test --release -p qme-core --test m4_types_and_clbg paired_abba_clbg_f64_benchmarks_vs_rust -- --nocapture
cargo test --release -p qme-core --test native_codegen_bench paired_abba_native_runtime_benchmark_and_profile -- --nocapture
```

---

## Case Study 3: Direct Same-Machine Head-to-Head vs. `blood 0.0.26` & SMT Interval Overflow Elision

Direct same-machine comparison against the official `anomalyco/blood` `v0.0.26` (`#9278c48e`, pinned by `anomalyco/blood-benchmarks/.blood-version`) and `Ubuntu clang 18.1.3` C on `Intel(R) Xeon(R) CPU @ 2.30GHz` (`x86-64-v3`, 2 warmups + 7 paired ABBA interleaved rounds, exact output parity verified before timing):

| Kernel (`N`) | Exact Parity | Blood `0.0.26` (`--release` / `--lto=thin`) | QME `-O3` (default) | QME `-O3` (`overflow-checks=yes`) | Clang `18.1` C `-O3` | QME `-O3` vs Blood-best | QME `ovf` vs Blood-best |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| **`nbody` (`5,000,000`)** | `-0.169083134` | `445.96` / **`383.14 ms`** | `404.51 ms` | `410.89 ms` | `294.85 ms` | `1.056×` | `1.072×` |
| **`spectral-norm` (`2,500`)** | `1.274224153` | `425.25` / `479.51 ms` | **`425.05 ms`** | `432.79 ms` *(was `501.56 ms`)* | `433.24 ms` | **`1.000×`** | `1.018×` |
| **`fannkuch-redux` (`10`)** | `73196 / 38` | **`316.75`** / `372.68 ms` | `366.50 ms` | `330.07 ms` | `343.07 ms` | `1.157×` | `1.042×` |
| **`binary-trees-arena` (`16`)** | `14985902` | `118.85` / `116.88 ms` | **`74.95 ms`** | **`101.61 ms`** *(was `106.42 ms`)* | `79.68 ms` | **`0.641×`** | **`0.869×`** |
| **4-Kernel Geomean** | **4/4 exact** | `1.000×` | **`0.941×`** vs Blood-best | **`0.997×`** vs Blood-best (`0.956×` vs `--release`) | `1.078×` QME / `1.143×` QME-ovf / `1.146×` Blood | **QME +6.3%** | **QME +0.3%** |

### How Refinement-Backed Interval Analysis Eliminated Overflow-Trap Unroll Penalties
Disassembly of `spectral-norm` under `-C overflow-checks=yes` showed a single `jo` overflow check on `ij * (ij + 1)` preventing LLVM from 4×-unrolling the inner loop (`501.56 ms` vs `425 ms`). Blood avoided this via `requires i < MAX_N && j < MAX_N`. Adding sound checked-`i128` interval tracking (`VarInfo::bounds` + `type_bounds` + `expr_bounds` + early-return guard narrowing + loop/mutation widening) plus constant-length `Array<T, K>` reslicing and `Nat`-typed `mut` non-negativity in `crates/qme-core/src/codegen_rust.rs` statically proves `(ij * (ij + 1)) / 2 + i + 1` fits in `i64` for `i, j: { v: Nat | v < 1000000000 }`, emitting `.wrapping_*` strictly where overflow is mathematically impossible and leaving unrefined arithmetic untouched. This restored full 4× unrolling (`21` `vdivsd` instructions), cutting `spectral-norm` (`overflow-checks=yes`) by **`68.8 ms` (`1.16×`)** to **`432.79 ms`** (`0.999×` Clang C) and bringing the 4-kernel overflow-checked geomean to **`0.997×` Blood-best**.

