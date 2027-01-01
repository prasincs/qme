//! Upstream conformance: `examples/pdqsort_inplace_slices.qme` against the unstable-sort tests of
//! the Rust standard library (`slice::sort_unstable`, a pattern-defeating quicksort).
//!
//! Source: https://github.com/rust-lang/rust commit 20ddd01716a87c0fcf06ae4752d85a4abc15bcdf
//! (rustc 1.100.1), `library/alloctests/tests/sort/{tests.rs,patterns.rs}`, module `unstable`.
//! Licence: MIT OR Apache-2.0, Copyright (c) The Rust Project Contributors.
//!
//! Upstream test names are kept. The pattern *shapes* are re-implemented here on a fixed-seed
//! xorshift generator (upstream seeds from the clock and uses the `rand` crates, so its values
//! differ from run to run anyway). Upstream checks sortedness and length; every case here
//! requires equality with `slice::sort_unstable`, which also implies a permutation.
//!
//! Two execution paths run the same `.qme` source:
//! * the built-in evaluator, for lengths up to [`EVAL_MAX_LEN`] (it copies the array on every
//!   access, so it is quadratic in the length);
//! * the compiled Rust backend at `i128` width, for every upstream `TEST_LENGTHS` entry.
//!
//! Not ported, because the example sorts `Int` arrays with the built-in order only: the other
//! element types (`cell_i32`, `string`, `f128`, `1k`, `dyn_val`, `box_value`), the comparator
//! tests (`deterministic_*`, `self_cmp_*`, `observable_is_less_*`, `panic_*`,
//! `violate_ord_*`, the `sort_by` half of `sort_vs_sort_by`), the `stability_*` tests (skipped
//! upstream for unstable sorts) and the two tests of the pattern generator (`fixed_seed*`).

use proptest::prelude::*;
use qme_core::codegen_rust::{IntWidth, OverflowMode, RustCodegenOptions, emit_rust_binary_source};
use qme_core::lang::{
    EvalValue, FnDecl, build_fn_tables, check_source, eval_fn_call_in_program, parse_program,
};
use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::OnceLock;

/// `TEST_LENGTHS` from upstream (the non-Miri, non-Emscripten list).
const TEST_LENGTHS: &[usize] = &[
    2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 20, 24, 30, 32, 33, 35, 50, 100, 200, 500, 1_000,
    2_048, 5_000, 10_000, 100_000, 1_100_000,
];
const EVAL_MAX_LEN: usize = 200;

fn source() -> String {
    let path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/pdqsort_inplace_slices.qme");
    fs::read_to_string(path).expect("read pdqsort_inplace_slices.qme")
}

fn fn_table() -> &'static BTreeMap<String, FnDecl> {
    static FNS: OnceLock<BTreeMap<String, FnDecl>> = OnceLock::new();
    FNS.get_or_init(|| {
        let src = source();
        let report = check_source(&src);
        assert!(report.is_ok(), "static check: {:?}", report.diagnostics);
        build_fn_tables(&parse_program(&src).expect("parse")).0
    })
}

/// Reads `[u64 len][len x i128]` records until EOF and checks each against `sort_unstable`.
const HARNESS_MAIN: &str = r#"
use std::io::Read;
let mut bytes = Vec::new();
std::io::stdin().read_to_end(&mut bytes).unwrap();
let mut at = 0usize;
let mut cases = 0usize;
let mut total = 0usize;
while at < bytes.len() {
    let n = u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap()) as usize;
    at += 8;
    let v: Vec<i128> = bytes[at..at + 16 * n]
        .chunks_exact(16)
        .map(|c| i128::from_le_bytes(c.try_into().unwrap()))
        .collect();
    at += 16 * n;
    let mut expected = v.clone();
    expected.sort_unstable();
    let got = quicksort_range(v, 0, n as i128 - 1);
    if got != expected {
        eprintln!("case {cases} (len {n}) differs from sort_unstable");
        std::process::exit(1);
    }
    if !is_sorted_checked(&got) {
        eprintln!("case {cases} (len {n}): is_sorted_checked returned false");
        std::process::exit(1);
    }
    cases += 1;
    total += n;
}
println!("OK {cases} {total}");
"#;

fn compiled_binary() -> &'static PathBuf {
    static BIN: OnceLock<PathBuf> = OnceLock::new();
    BIN.get_or_init(|| {
        let opts = RustCodegenOptions {
            int_width: IntWidth::I128,
            fold_comptime: true,
            emit_forbid_unsafe: true,
            overflow: OverflowMode::Trap,
            extern_linkage: Default::default(),
        };
        let emitted = emit_rust_binary_source(&source(), HARNESS_MAIN, &opts).expect("emit Rust");
        let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("upstream_sort_{}", std::process::id()));
        fs::create_dir_all(&dir).expect("create dir");
        let rs = dir.join("harness.rs");
        let bin = dir.join("harness");
        fs::write(&rs, emitted.rust_source).expect("write harness");
        let out = Command::new("rustc")
            .args(["--edition=2024", "-C", "opt-level=3", "-o"])
            .arg(&bin)
            .arg(&rs)
            .output()
            .expect("spawn rustc");
        assert!(
            out.status.success(),
            "rustc failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        bin
    })
}

fn check_compiled(cases: &[Vec<i128>]) {
    let mut bytes = Vec::new();
    for case in cases {
        bytes.extend_from_slice(&(case.len() as u64).to_le_bytes());
        for x in case {
            bytes.extend_from_slice(&x.to_le_bytes());
        }
    }
    let mut child = Command::new(compiled_binary())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn harness");
    child
        .stdin
        .take()
        .expect("stdin")
        .write_all(&bytes)
        .expect("write cases");
    let out = child.wait_with_output().expect("harness");
    assert!(
        out.status.success(),
        "compiled sort failed ({}):\n{}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    let total: usize = cases.iter().map(Vec::len).sum();
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        format!("OK {} {total}", cases.len())
    );
}

fn eval_sort(xs: &[i128]) -> Vec<i128> {
    let args = vec![
        EvalValue::Array(xs.iter().copied().map(EvalValue::Int).collect()),
        EvalValue::Int(0),
        EvalValue::Int(xs.len() as i128 - 1),
    ];
    match eval_fn_call_in_program("quicksort_range", args, fn_table()).expect("eval") {
        EvalValue::Array(elems) => elems
            .into_iter()
            .map(|e| match e {
                EvalValue::Int(n) => n,
                other => panic!("expected Int, got {other}"),
            })
            .collect(),
        other => panic!("expected Array, got {other}"),
    }
}

fn check_eval(xs: &[i128]) {
    let mut expected = xs.to_vec();
    expected.sort_unstable();
    assert_eq!(eval_sort(xs), expected, "input {xs:?}");
}

/// Both execution paths; the evaluator only for the short cases.
fn check_both(cases: &[Vec<i128>]) {
    for case in cases.iter().filter(|c| c.len() <= EVAL_MAX_LEN) {
        check_eval(case);
    }
    check_compiled(cases);
}

// --- Pattern generators (shapes from `patterns.rs`) ---

struct XorShift(u64);

impl XorShift {
    fn new(seed: u64) -> Self {
        Self(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    /// Uniform in `lo..=hi`.
    fn uniform(&mut self, lo: i64, hi: i64) -> i64 {
        lo + (self.next() % (hi - lo + 1) as u64) as i64
    }
}

fn random(len: usize) -> Vec<i32> {
    let mut rng = XorShift::new(1);
    (0..len).map(|_| (rng.next() >> 32) as u32 as i32).collect()
}

/// `0..bound`.
fn random_uniform(len: usize, bound: i64) -> Vec<i32> {
    let mut rng = XorShift::new(2);
    (0..len).map(|_| rng.uniform(0, bound - 1) as i32).collect()
}

fn random_zipf(len: usize, exponent: f64) -> Vec<i32> {
    let mut cumulative = Vec::with_capacity(len);
    let mut total = 0.0f64;
    for k in 1..=len {
        total += (k as f64).powf(-exponent);
        cumulative.push(total);
    }
    let mut rng = XorShift::new(3);
    (0..len)
        .map(|_| {
            let u = (rng.next() >> 11) as f64 / (1u64 << 53) as f64 * total;
            cumulative.partition_point(|&c| c < u) as i32 + 1
        })
        .collect()
}

fn random_sorted(len: usize, sorted_percent: f64) -> Vec<i32> {
    let mut v = random(len);
    let sorted_len = ((len as f64) * (sorted_percent / 100.0)).round() as usize;
    v[0..sorted_len].sort_unstable();
    v
}

fn all_equal(len: usize) -> Vec<i32> {
    vec![66; len]
}

fn ascending(len: usize) -> Vec<i32> {
    (0..len as i32).collect()
}

fn descending(len: usize) -> Vec<i32> {
    (0..len as i32).rev().collect()
}

fn sort_direction(chunk: &mut [i32], rng: &mut XorShift) {
    chunk.sort_unstable();
    if rng.uniform(0, 1) == 1 {
        chunk.reverse();
    }
}

fn saw_mixed(len: usize) -> Vec<i32> {
    let saw_count = (len as f64).log2().round() as usize;
    let mut vals = random(len);
    let mut rng = XorShift::new(4);
    for chunk in vals.chunks_mut(len / saw_count.max(1)) {
        sort_direction(chunk, &mut rng);
    }
    vals
}

/// Chunk lengths in `20..50`, as `saw_mixed_range(len, 20..50)`.
fn saw_mixed_range(len: usize) -> Vec<i32> {
    let mut vals = random(len);
    let mut rng = XorShift::new(5);
    let mut at = 0;
    while at < len {
        let end = (at + rng.uniform(20, 49) as usize).min(len);
        sort_direction(&mut vals[at..end], &mut rng);
        at = end;
    }
    vals
}

fn pipe_organ(len: usize) -> Vec<i32> {
    let mut vals = random(len);
    vals[..len / 2].sort_unstable();
    vals[len / 2..].sort_unstable_by(|a, b| b.cmp(a));
    vals
}

fn narrow(len: usize) -> Vec<i32> {
    let top = (len as f64).log2().round() as i64 * 100;
    random_uniform(len, top + 1)
}

// --- Value maps ---

fn shift_i32_to_u32(val: i32) -> u32 {
    (i64::from(val) + i64::from(i32::MAX) + 1) as u32
}

fn as_i32(val: i32) -> i128 {
    i128::from(val)
}

/// `extend_i32_to_u64`.
fn as_u64(val: i32) -> i128 {
    i128::from(u64::from(shift_i32_to_u32(val)) * i32::MAX as u64)
}

/// `extend_i32_to_u128`; the largest result is below `2^96`, so it fits `i128`.
fn as_u128(val: i32) -> i128 {
    i128::from(shift_i32_to_u32(val)) * i128::from(i64::MAX)
}

fn run_pattern(lengths: &[usize], map: fn(i32) -> i128, pattern: impl Fn(usize) -> Vec<i32>) {
    let cases: Vec<Vec<i128>> = lengths
        .iter()
        .map(|&len| pattern(len).into_iter().map(map).collect())
        .collect();
    check_both(&cases);
}

macro_rules! patterns {
    ($lengths:expr, $map:expr, { $($name:ident => $pattern:expr,)* }) => {$(
        #[test]
        fn $name() {
            run_pattern($lengths, $map, $pattern);
        }
    )*};
}

patterns!(TEST_LENGTHS, as_i32, {
    correct_i32_random => random,
    correct_i32_random_z1 => |n| random_zipf(n, 1.0),
    correct_i32_random_d2 => |n| random_uniform(n, 2),
    correct_i32_random_d20 => |n| random_uniform(n, 16),
    correct_i32_random_s95 => |n| random_sorted(n, 95.0),
    correct_i32_ascending => ascending,
    correct_i32_descending => descending,
    correct_i32_saw_mixed => saw_mixed,
    correct_i32_random_d4 => |n| random_uniform(n, 4),
    correct_i32_random_d8 => |n| random_uniform(n, 8),
    correct_i32_random_d311 => |n| random_uniform(n, 311),
    correct_i32_random_d1024 => |n| random_uniform(n, 1024),
    correct_i32_random_z1_03 => |n| random_zipf(n, 1.03),
    correct_i32_random_z2 => |n| random_zipf(n, 2.0),
    correct_i32_random_s50 => |n| random_sorted(n, 50.0),
    correct_i32_narrow => narrow,
    correct_i32_all_equal => all_equal,
    correct_i32_saw_mixed_range => saw_mixed_range,
    correct_i32_pipe_organ => pipe_organ,
});

patterns!(TEST_LENGTHS, as_u64, {
    correct_u64_random => random,
    correct_u64_random_z1 => |n| random_zipf(n, 1.0),
    correct_u64_random_d2 => |n| random_uniform(n, 2),
    correct_u64_random_d20 => |n| random_uniform(n, 16),
    correct_u64_random_s95 => |n| random_sorted(n, 95.0),
    correct_u64_ascending => ascending,
    correct_u64_descending => descending,
    correct_u64_saw_mixed => saw_mixed,
});

// Upstream stops `u128` two lengths short.
patterns!(&TEST_LENGTHS[..TEST_LENGTHS.len() - 2], as_u128, {
    correct_u128_random => random,
    correct_u128_random_z1 => |n| random_zipf(n, 1.0),
    correct_u128_random_d2 => |n| random_uniform(n, 2),
    correct_u128_random_d20 => |n| random_uniform(n, 16),
    correct_u128_random_s95 => |n| random_sorted(n, 95.0),
    correct_u128_ascending => ascending,
    correct_u128_descending => descending,
    correct_u128_saw_mixed => saw_mixed,
});

/// The `i32` cases of `basic_impl`; its `()` cases have no `Int` equivalent.
#[test]
fn basic() {
    let cases: Vec<Vec<i128>> = vec![
        vec![],
        vec![77],
        vec![2, 3],
        vec![2, 3, 6],
        vec![2, 3, 99, 6],
        vec![2, 7709, 400, 90932],
        vec![15, -1, 3, -1, -3, -1, 7],
    ];
    check_both(&cases);
}

#[test]
fn int_edge() {
    let (lo, hi) = (i128::from(i32::MIN), i128::from(i32::MAX));
    let top = i128::from(u64::MAX);
    let mut cases: Vec<Vec<i128>> = vec![
        vec![lo, hi],
        vec![hi, lo],
        vec![lo, 3],
        vec![lo, -3],
        vec![lo, -3, hi],
        vec![lo, -3, hi, lo, 5],
        vec![hi, 3, lo, 5, lo, -3, 60, 200, 50, 7, 10],
        vec![0, top],
        vec![top, 0],
        vec![0, 3],
        vec![0, top - 3],
        vec![0, top - 3, top],
        vec![0, top - 3, top, 0, 5],
        vec![top, 3, 0, 5, 0, top - 3, 60, 200, 50, 7, 10],
    ];
    let mut large: Vec<i128> = random(TEST_LENGTHS[TEST_LENGTHS.len() - 2])
        .into_iter()
        .map(as_i32)
        .collect();
    large.extend([hi, lo, hi]);
    cases.push(large);
    check_both(&cases);
}

/// The `sort` half of `sort_vs_sort_by`.
#[test]
fn sort_vs_sort_by() {
    let input = vec![800, 3, -801, 5, -801, -3, 60, 200, 50, 7, 10];
    assert_eq!(
        eval_sort(&input),
        [-801, -801, -3, 3, 5, 7, 10, 50, 60, 200, 800]
    );
    check_compiled(&[input]);
}

// --- Further quicksort patterns (not named upstream tests) ---

/// Lengths around the insertion-sort cut-off (`hi - lo <= 8`) and around powers of two.
fn boundary_lengths() -> Vec<usize> {
    let mut lens: Vec<usize> = (0..=40).collect();
    for p in 6..=11 {
        lens.extend([(1 << p) - 1, 1 << p, (1 << p) + 1]);
    }
    lens
}

#[test]
fn organ_pipe_sawtooth_few_distinct_and_one_swap() {
    let mut cases = Vec::new();
    for n in boundary_lengths() {
        let n_i = n as i128;
        // Exact organ pipe, several saw-tooth periods, few distinct values.
        cases.push((0..n_i).map(|i| i.min(n_i - 1 - i)).collect());
        for period in [2, 3, 9, 16] {
            cases.push((0..n_i).map(|i| i % period).collect());
        }
        cases.push((0..n_i).map(|i| (i * 7) % 3).collect());
        // Sorted except for one swap.
        for (a, b) in [(0, n.wrapping_sub(1)), (n / 2, n / 2 + 1), (0, n / 2)] {
            let mut v: Vec<i128> = (0..n_i).collect();
            if a < n && b < n {
                v.swap(a, b);
            }
            cases.push(v);
        }
        cases.push((0..n_i).rev().collect());
        cases.push(vec![-4; n]);
    }
    check_both(&cases);
}

/// M. D. McIlroy, "A Killer Adversary for Quicksort" (1999), run against a transcription of the
/// example's algorithm: it builds the input on which this median-of-three recurses deepest.
fn median3_killer(n: usize) -> Vec<i128> {
    struct Adversary {
        val: Vec<usize>,
        gas: usize,
        solid: usize,
        candidate: usize,
    }
    impl Adversary {
        fn cmp(&mut self, x: usize, y: usize) -> std::cmp::Ordering {
            if self.val[x] == self.gas && self.val[y] == self.gas {
                let frozen = if x == self.candidate { x } else { y };
                self.val[frozen] = self.solid;
                self.solid += 1;
            }
            if self.val[x] == self.gas {
                self.candidate = x;
            } else if self.val[y] == self.gas {
                self.candidate = y;
            }
            self.val[x].cmp(&self.val[y])
        }
    }
    let mut adv = Adversary {
        val: vec![n; n],
        gas: n,
        solid: 0,
        candidate: 0,
    };
    let mut a: Vec<usize> = (0..n).collect();
    // Explicit work list, so that building the adversary input does not recurse.
    let mut work = vec![(0isize, n as isize - 1)];
    while let Some((lo, hi)) = work.pop() {
        if lo >= hi {
            continue;
        }
        let at = |i: isize| i as usize;
        if hi - lo <= 8 {
            for i in lo + 1..=hi {
                let key = a[at(i)];
                let mut j = i - 1;
                while j >= lo && adv.cmp(a[at(j)], key).is_gt() {
                    a[at(j + 1)] = a[at(j)];
                    j -= 1;
                }
                a[at(j + 1)] = key;
            }
            continue;
        }
        let (x, y, z) = (a[at(lo)], a[at(lo + (hi - lo) / 2)], a[at(hi)]);
        let mut le = |p: usize, q: usize| adv.cmp(p, q).is_le();
        let pivot = if (le(x, y) && le(y, z)) || (le(z, y) && le(y, x)) {
            y
        } else if (le(y, x) && le(x, z)) || (le(z, x) && le(x, y)) {
            x
        } else {
            z
        };
        let (mut i, mut j) = (lo - 1, hi + 1);
        loop {
            i += 1;
            while adv.cmp(a[at(i)], pivot).is_lt() {
                i += 1;
            }
            j -= 1;
            while adv.cmp(a[at(j)], pivot).is_gt() {
                j -= 1;
            }
            if i >= j {
                break;
            }
            a.swap(at(i), at(j));
        }
        work.push((j + 1, hi));
        work.push((lo, j));
    }
    adv.val.iter().map(|&v| v as i128).collect()
}

/// Quadratic-time input for median-of-three must not overflow the evaluator's stack.
#[test]
fn median3_killer_in_evaluator() {
    for n in [64, 200, 600] {
        check_eval(&median3_killer(n));
    }
}

#[test]
fn median3_killer_compiled() {
    check_compiled(&[
        median3_killer(1_000),
        median3_killer(10_000),
        median3_killer(30_000),
    ]);
}

fn input() -> impl Strategy<Value = Vec<i128>> {
    prop_oneof![
        proptest::collection::vec(-3i128..=3, 0..=128),
        proptest::collection::vec(any::<i64>().prop_map(i128::from), 0..=128),
        proptest::collection::vec(any::<i128>(), 0..=64),
    ]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]

    #[test]
    fn differential_sort_unstable(xs in input()) {
        check_eval(&xs);
    }
}

#[test]
fn differential_sort_unstable_compiled() {
    let mut rng = XorShift::new(6);
    let cases: Vec<Vec<i128>> = (0..4_000)
        .map(|_| {
            let len = rng.uniform(0, 300) as usize;
            let spread = [2, 16, 1 << 20, i64::MAX / 4][rng.uniform(0, 3) as usize];
            (0..len)
                .map(|_| i128::from(rng.uniform(-spread, spread)))
                .collect()
        })
        .collect();
    check_compiled(&cases);
}

/// The heapsort fallback on its own, and both entry points on an inner range: only `lo..=hi` may
/// change.
#[test]
fn heapsort_fallback_and_subranges() {
    let mut rng = XorShift::new(7);
    for len in 2..=40usize {
        let xs: Vec<i128> = (0..len).map(|_| i128::from(rng.uniform(-5, 5))).collect();
        let lo = rng.uniform(0, len as i64 - 1) as usize;
        let hi = rng.uniform(lo as i64, len as i64 - 1) as usize;
        for (name, lo, hi) in [
            ("heapsort_range", 0, len - 1),
            ("heapsort_range", lo, hi),
            ("quicksort_range", lo, hi),
        ] {
            let args = vec![
                EvalValue::Array(xs.iter().copied().map(EvalValue::Int).collect()),
                EvalValue::Int(lo as i128),
                EvalValue::Int(hi as i128),
            ];
            let got = eval_fn_call_in_program(name, args, fn_table()).expect("eval");
            let mut expected = xs.clone();
            expected[lo..=hi].sort_unstable();
            let expected = EvalValue::Array(expected.into_iter().map(EvalValue::Int).collect());
            assert_eq!(got, expected, "{name}({xs:?}, {lo}, {hi})");
        }
    }
}
