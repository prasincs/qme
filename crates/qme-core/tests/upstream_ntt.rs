//! Upstream conformance: `examples/ntt_kyber.qme` against the Kyber reference ring arithmetic.
//!
//! Source: https://github.com/pq-crystals/kyber commit 3edd5af5991927164edd4aacebfcbee00b8064e7,
//! `ref/reduce.c`, `ref/ntt.c`, `ref/poly.c` (CC0-1.0 or Apache-2.0); FIPS 203 sections 4.3.
//!
//! The reference has no unit tests for these functions, so the oracles are:
//! * `ref_*` below, a Rust re-implementation of the C functions in wrapping `i16` / `i32`
//!   arithmetic using the official `zetas` table copied from `ntt.c`;
//! * the defining congruences, and schoolbook multiplication in `Z_q[X]/(X^n + 1)`.
//!
//! This covers the reductions, `ntt`, `invntt`, `basemul` and polynomial multiplication. It is
//! NOT a FIPS 203 conformance test: the KEM (sampling, hashing, encoding, compression, the K-PKE
//! and ML-KEM algorithms and their known-answer tests) is not implemented.

use proptest::prelude::*;
use qme_core::codegen_rust::{IntWidth, OverflowMode, RustCodegenOptions, emit_rust_binary_source};
use qme_core::lang::{
    EvalValue, FnDecl, build_fn_tables, check_source, eval_fn_call_in_program, parse_program,
};
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::OnceLock;

const Q: i128 = 3329;

/// `zetas` from `ref/ntt.c`.
const ZETAS: [i16; 128] = [
    -1044, -758, -359, -1517, 1493, 1422, 287, 202, -171, 622, 1577, 182, 962, -1202, -1474, 1468,
    573, -1325, 264, 383, -829, 1458, -1602, -130, -681, 1017, 732, 608, -1542, 411, -205, -1571,
    1223, 652, -552, 1015, -1293, 1491, -282, -1544, 516, -8, -320, -666, -1618, -1162, 126, 1469,
    -853, -90, -271, 830, 107, -1421, -247, -951, -398, 961, -1508, -725, 448, -1065, 677, -1275,
    -1103, 430, 555, 843, -1251, 871, 1550, 105, 422, 587, 177, -235, -291, -460, 1574, 1653, -246,
    778, 1159, -147, -777, 1483, -602, 1119, -1590, 644, -872, 349, 418, 329, -156, -75, 817, 1097,
    603, 610, 1322, -1285, -1465, 384, -1215, -136, 1218, -1335, -874, 220, -1187, -1659, -1185,
    -1530, -1278, 794, -1510, -854, -870, 478, -108, -308, 996, 991, 958, -1460, 1522, 1628,
];

// --- Rust re-implementation of the reference (the oracle) ---

fn ref_montgomery_reduce(a: i32) -> i16 {
    let t = (a as i16).wrapping_mul(-3327);
    ((a - i32::from(t) * 3329) >> 16) as i16
}

fn ref_barrett_reduce(a: i16) -> i16 {
    let v: i16 = (((1i32 << 26) + 3329 / 2) / 3329) as i16;
    let t = ((i32::from(v) * i32::from(a) + (1 << 25)) >> 26) as i16;
    a.wrapping_sub(t.wrapping_mul(3329))
}

fn ref_fqmul(a: i16, b: i16) -> i16 {
    ref_montgomery_reduce(i32::from(a) * i32::from(b))
}

// The additions below are plain (not wrapping): a debug build panics if one left `i16`.
fn ref_ntt(r: &mut [i16; 256]) {
    let mut k = 1;
    let mut len = 128;
    while len >= 2 {
        for start in (0..256).step_by(2 * len) {
            let zeta = ZETAS[k];
            k += 1;
            for j in start..start + len {
                let t = ref_fqmul(zeta, r[j + len]);
                r[j + len] = r[j] - t;
                r[j] += t;
            }
        }
        len >>= 1;
    }
}

fn ref_invntt(r: &mut [i16; 256]) {
    let mut k = 127;
    let mut len = 2;
    while len <= 128 {
        for start in (0..256).step_by(2 * len) {
            let zeta = ZETAS[k];
            k -= 1;
            for j in start..start + len {
                let t = r[j];
                r[j] = ref_barrett_reduce(t + r[j + len]);
                r[j + len] -= t;
                r[j + len] = ref_fqmul(zeta, r[j + len]);
            }
        }
        len <<= 1;
    }
    for x in r.iter_mut() {
        *x = ref_fqmul(*x, 1441);
    }
}

fn ref_basemul(a: [i16; 2], b: [i16; 2], zeta: i16) -> [i16; 2] {
    [
        ref_fqmul(ref_fqmul(a[1], b[1]), zeta) + ref_fqmul(a[0], b[0]),
        ref_fqmul(a[0], b[1]) + ref_fqmul(a[1], b[0]),
    ]
}

fn ref_poly_basemul(a: &[i16; 256], b: &[i16; 256]) -> [i16; 256] {
    let mut r = [0i16; 256];
    for i in 0..64 {
        for (half, zeta) in [(0, ZETAS[64 + i]), (1, -ZETAS[64 + i])] {
            let at = 4 * i + 2 * half;
            let c = ref_basemul([a[at], a[at + 1]], [b[at], b[at + 1]], zeta);
            r[at..at + 2].copy_from_slice(&c);
        }
    }
    r
}

/// `poly_ntt`: `ntt` followed by `poly_reduce`.
fn ref_poly_ntt(mut r: [i16; 256]) -> [i16; 256] {
    ref_ntt(&mut r);
    r.map(ref_barrett_reduce)
}

// --- QME through the evaluator ---

fn source() -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/ntt_kyber.qme");
    fs::read_to_string(path).expect("read ntt_kyber.qme")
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

fn call(name: &str, args: Vec<EvalValue>) -> EvalValue {
    eval_fn_call_in_program(name, args, fn_table()).unwrap_or_else(|e| panic!("eval {name}: {e}"))
}

fn int(x: i128) -> EvalValue {
    EvalValue::Int(x)
}

fn array(xs: &[i128]) -> EvalValue {
    EvalValue::Array(xs.iter().copied().map(EvalValue::Int).collect())
}

fn to_int(v: &EvalValue) -> i128 {
    match v {
        EvalValue::Int(n) => *n,
        other => panic!("expected Int, got {other}"),
    }
}

fn to_vec(v: EvalValue) -> Vec<i128> {
    match v {
        EvalValue::Array(elems) => elems.iter().map(to_int).collect(),
        other => panic!("expected Array, got {other}"),
    }
}

fn scalar(name: &str, args: &[i128]) -> i128 {
    to_int(&call(name, args.iter().map(|&x| int(x)).collect()))
}

fn wide(p: &[i16; 256]) -> Vec<i128> {
    p.iter().map(|&x| i128::from(x)).collect()
}

fn mod_q(xs: &[i128], q: i128) -> Vec<i128> {
    xs.iter().map(|x| x.rem_euclid(q)).collect()
}

/// Evenly spread samples of `lo..=hi`, plus both ends.
fn samples(lo: i128, hi: i128, count: i128) -> impl Iterator<Item = i128> {
    let step = ((hi - lo) / count).max(1) | 1;
    (0..)
        .map(move |i| lo + i * step)
        .take_while(move |&x| x <= hi)
        .chain([hi, hi - 1, lo + 1])
}

// --- QME through the compiled Rust backend (i64, trapping), for the full input ranges ---

/// Compiles the example with the given `main` body and requires it to print `OK`.
fn run_compiled(tag: &str, main_body: &str) {
    let opts = RustCodegenOptions {
        int_width: IntWidth::I64,
        fold_comptime: true,
        emit_forbid_unsafe: true,
        overflow: OverflowMode::Trap,
        extern_linkage: Default::default(),
    };
    let body = format!("{main_body}\nprintln!(\"OK\");");
    let emitted = emit_rust_binary_source(&source(), &body, &opts).expect("emit Rust");
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("upstream_ntt_{tag}_{}", std::process::id()));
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
    let out = Command::new(&bin).output().expect("run harness");
    assert!(
        out.status.success() && String::from_utf8_lossy(&out.stdout).trim() == "OK",
        "compiled check failed ({}):\n{}{}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    fs::remove_dir_all(&dir).ok();
}

// ============================================================================
// reduce.c: `barrett_reduce`, `montgomery_reduce`
// ============================================================================

#[test]
fn kyber_barrett_reduce_all_int16() {
    for a in samples(-32768, 32767, 1500) {
        let want = i128::from(ref_barrett_reduce(a as i16));
        assert_eq!(scalar("kyber_barrett_reduce", &[a]), want, "a = {a}");
    }
    // Every int16, compiled; also the documented range and congruence.
    run_compiled(
        "barrett16",
        r#"
fn reference(a: i16) -> i16 {
    let t = ((20159i32 * i32::from(a) + (1 << 25)) >> 26) as i16;
    a.wrapping_sub(t.wrapping_mul(3329))
}
for a in i16::MIN..=i16::MAX {
    let got = kyber_barrett_reduce(i64::from(a));
    assert_eq!(got, i64::from(reference(a)), "a = {a}");
    assert!((-1664..=1664).contains(&got) && (got - i64::from(a)) % 3329 == 0, "a = {a}");
}
"#,
    );
}

#[test]
fn kyber_montgomery_reduce_full_range() {
    let (lo, hi) = (-Q * 32768, Q * 32768 - 1);
    // Includes the inputs whose low half is exactly 0x7fff / 0x8000 (the `int16_t` cast boundary).
    let edges = [0, 1, -1, 32767, 32768, 32769, -32768, -32769, 65535, 65536];
    for a in samples(lo, hi, 3000).chain(edges) {
        let want = i128::from(ref_montgomery_reduce(a as i32));
        assert_eq!(scalar("kyber_montgomery_reduce", &[a]), want, "a = {a}");
    }
    // All 218,169,344 inputs of the documented range, compiled.
    run_compiled(
        "mont16",
        r#"
fn reference(a: i32) -> i16 {
    let t = (a as i16).wrapping_mul(-3327);
    ((a - i32::from(t) * 3329) >> 16) as i16
}
for a in -3329i64 * 32768..3329 * 32768 {
    let got = kyber_montgomery_reduce(a);
    assert_eq!(got, i64::from(reference(a as i32)), "a = {a}");
    assert!(got > -3329 && got < 3329 && ((got << 16) - a) % 3329 == 0, "a = {a}");
}
"#,
    );
}

// ============================================================================
// The example's unsigned reductions (result in [0, q), unlike the reference's signed ones)
// ============================================================================

/// Moduli covering the constant sizes: below and above 2^14, and above 2^16.
const PRIMES: [i128; 7] = [17, 3329, 7681, 12289, 40961, 65537, 786_433];

/// `(k, mu)` or `(r, q_inv)` of the strategy `reduction_for` selects.
fn constants(q: i128, mode: i128) -> (i128, i128) {
    match call("reduction_for", vec![int(q), int(mode)]) {
        EvalValue::Enum { fields, .. } => (to_int(&fields[0]), to_int(&fields[1])),
        other => panic!("expected Reduction, got {other}"),
    }
}

#[test]
fn reduce_barrett_is_mod_q_on_zero_to_q_squared() {
    for q in PRIMES {
        let (k, mu) = constants(q, 1);
        for x in samples(0, q * q - 1, 2000).chain([q - 1, q, 2 * q - 1, (q - 1) * (q - 1)]) {
            let got = scalar("reduce_barrett", &[x, q, k, mu]);
            assert_eq!(got, x % q, "reduce_barrett({x}) mod {q}");
        }
    }
    // Every x below q^2 for Kyber's q and two more primes; dense samples for the larger ones.
    run_compiled(
        "barrett",
        r#"
for q in [17i64, 3329, 7681, 12289, 40961, 65537, 786433] {
    let Reduction::Barrett(k, mu) = reduction_for(q, 1) else { panic!("not Barrett") };
    let top = q * q;
    let step = if top <= 200_000_000 { 1 } else { top / 20_000_000 };
    let check = |x: i64| assert_eq!(reduce_barrett(x, q, k, mu), x % q, "x = {x}, q = {q}");
    (0..top).step_by(step as usize).for_each(check);
    // Just below and at every multiple of q near the top of the range.
    ((top - 200 * q).max(0)..top).for_each(check);
}
"#,
    );
}

fn check_montgomery(q: i128, t: i128) {
    let (r, q_inv) = constants(q, 2);
    let got = scalar("reduce_montgomery", &[t, q, r, q_inv]);
    assert!(
        (0..q).contains(&got),
        "reduce_montgomery({t}) mod {q} = {got}"
    );
    assert_eq!((got << r) % q, t % q, "reduce_montgomery({t}) mod {q}");
}

#[test]
fn reduce_montgomery_divides_by_r_on_zero_to_q_r() {
    for q in PRIMES {
        let (r, _) = constants(q, 2);
        for t in samples(0, q * (1 << r) - 1, 2000).chain([q - 1, q, (q - 1) * (q - 1)]) {
            check_montgomery(q, t);
        }
    }
    // All t below q * 2^16 = 218,169,344 for Kyber's q; dense samples for the other primes.
    run_compiled(
        "mont",
        r#"
for q in [17i64, 3329, 7681, 12289, 40961, 65537, 786433] {
    let Reduction::Montgomery(r, q_inv, _) = reduction_for(q, 2) else { panic!("not Montgomery") };
    let top = q << r;
    let step = if q == 3329 || top <= 20_000_000 { 1 } else { top / 20_000_000 };
    for t in (0..top).step_by(step as usize).chain(top - 1000..top) {
        let got = reduce_montgomery(t, q, r, q_inv);
        assert!((0..q).contains(&got) && ((got << r) - t) % q == 0, "t = {t}, q = {q}");
    }
}
"#,
    );
}

#[test]
fn mod_mul_poly_all_residue_pairs_q3329() {
    run_compiled(
        "modmul",
        r#"
for mode in 0..3 {
    let red = reduction_for(3329, mode);
    for a in 0..3329i64 {
        for b in 0..3329i64 {
            assert_eq!(mod_mul_poly(a, b, 3329, &red), a * b % 3329, "{a} * {b}, mode {mode}");
        }
    }
}
"#,
    );
}

// ============================================================================
// Complete negacyclic NTT: `poly_mul_ntt` vs schoolbook in Z_q[X]/(X^n + 1)
// ============================================================================

fn schoolbook(a: &[i128], b: &[i128], q: i128) -> Vec<i128> {
    let n = a.len();
    let mut out = vec![0i128; n];
    for i in 0..n {
        for j in 0..n {
            let sign = if i + j < n { 1 } else { -1 };
            out[(i + j) % n] += sign * a[i] * b[j];
        }
    }
    mod_q(&out, q)
}

fn pow_mod(mut base: i128, mut exp: i128, q: i128) -> i128 {
    let mut out = 1;
    while exp > 0 {
        if exp & 1 == 1 {
            out = out * base % q;
        }
        base = base * base % q;
        exp >>= 1;
    }
    out
}

/// A primitive `2n`-th root of unity mod the prime `q`, for `n` a power of two.
fn psi_for(q: i128, n: usize) -> i128 {
    let n = n as i128;
    assert_eq!((q - 1) % (2 * n), 0);
    (2..q)
        .map(|g| pow_mod(g, (q - 1) / (2 * n), q))
        .find(|&psi| pow_mod(psi, n, q) == q - 1)
        .expect("root of unity")
}

fn check_poly_mul(q: i128, a: &[i128], b: &[i128]) {
    let n = a.len();
    let want = schoolbook(a, b, q);
    for mode in 0..3 {
        let got = call(
            "poly_mul_ntt",
            vec![
                array(a),
                array(b),
                int(q),
                int(psi_for(q, n)),
                int(n.trailing_zeros().into()),
                int(mode),
            ],
        );
        assert_eq!(to_vec(got), want, "q = {q}, n = {n}, mode = {mode}");
    }
}

/// Pseudo-random, all `q - 1`, zero, one and `X^(n-1)` polynomials.
fn test_polys(q: i128, n: usize) -> Vec<Vec<i128>> {
    let mut seed = (q as u64) << 16 | n as u64;
    let mut random = || {
        (0..n)
            .map(|_| {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                i128::from(seed >> 1) % q
            })
            .collect::<Vec<_>>()
    };
    let unit = |at: usize| (0..n).map(|i| i128::from(i == at)).collect();
    vec![
        random(),
        random(),
        vec![q - 1; n],
        vec![0; n],
        unit(0),
        unit(n - 1),
    ]
}

/// `(q, largest n tested)`; `2n` divides `q - 1`.
const RINGS: [(i128, usize); 7] = [
    (17, 8),
    (3329, 128),
    (7681, 256),
    (12289, 256),
    (40961, 64),
    (65537, 64),
    (786_433, 64),
];

#[test]
fn poly_mul_ntt_matches_schoolbook_for_every_ring() {
    for (q, max_n) in RINGS {
        let mut n = 1;
        while n <= max_n {
            let polys = test_polys(q, n);
            // The evaluator copies arrays on every access; keep its pairs few for large n.
            let others = if n <= 16 { polys.len() } else { 3 };
            for b in &polys[..others] {
                check_poly_mul(q, &polys[0], b);
            }
            check_poly_mul(q, &polys[2], &polys[2]);
            check_poly_mul(q, &polys[5], &polys[5]);
            n *= 2;
        }
    }
}

/// Inputs outside `[0, q)` are normalized by the transform.
#[test]
fn poly_mul_ntt_accepts_unnormalized_coefficients() {
    let a = [-1, 3329, -3329, 6660, -10_000, 1, 2, 1_000_000];
    let b = [5, -5, 9999, 3328, -3328, 0, 7, -1_000_000];
    check_poly_mul(Q, &a, &b);
}

// ============================================================================
// ntt.c / poly.c: Kyber's incomplete NTT, n = 256, q = 3329, zeta = 17
// ============================================================================

#[test]
fn kyber_zetas_match_official_table() {
    let want: Vec<i128> = ZETAS.iter().map(|&z| i128::from(z)).collect();
    assert_eq!(to_vec(call("kyber_zetas", vec![])), want);
}

/// Coefficients in `(-q, q)`, the precondition of the reference's `int16_t` arithmetic.
fn kyber_inputs() -> Vec<[i16; 256]> {
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    let mut random = |bound: i64| {
        std::array::from_fn(|_| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            ((seed >> 1) as i64 % (2 * bound - 1) - (bound - 1)) as i16
        })
    };
    let mut inputs: Vec<[i16; 256]> = (0..6).map(|_| random(3329)).collect();
    inputs.extend([
        [0; 256],
        [3328; 256],
        [-3328; 256],
        std::array::from_fn(|i| if i % 2 == 0 { 3328 } else { -3328 }),
        std::array::from_fn(|i| i16::from(i == 0)),
        std::array::from_fn(|i| i16::from(i == 255)),
        std::array::from_fn(|i| i as i16),
    ]);
    inputs
}

fn check_kyber_transforms(p: &[i16; 256]) {
    let mut forward = *p;
    ref_ntt(&mut forward);
    let got = to_vec(call("kyber_ntt", vec![array(&wide(p))]));
    assert_eq!(got, wide(&forward), "ntt");

    let mut inverse = forward.map(ref_barrett_reduce);
    let reduced = to_vec(call("kyber_poly_reduce", vec![array(&wide(&forward))]));
    assert_eq!(reduced, wide(&inverse), "poly_reduce");
    ref_invntt(&mut inverse);
    let back = to_vec(call("kyber_invntt_tomont", vec![array(&reduced)]));
    assert_eq!(back, wide(&inverse), "invntt");
    // invntt(ntt(p)) == p * R mod q, R = 2^16.
    let scaled: Vec<i128> = wide(p).iter().map(|x| x << 16).collect();
    assert_eq!(mod_q(&back, Q), mod_q(&scaled, Q), "round trip");
}

#[test]
fn kyber_ntt_and_invntt_match_reference() {
    for p in kyber_inputs() {
        check_kyber_transforms(&p);
    }
}

#[test]
fn kyber_basemul_matches_reference() {
    let values = [-3328i16, -1665, -1664, -1, 0, 1, 17, 1664, 3328];
    for (i, &zeta) in ZETAS[64..].iter().enumerate() {
        let a = [values[i % 9], values[(i / 9) % 9]];
        let b = [values[(i + 4) % 9], values[(i + 7) % 9]];
        for z in [zeta, -zeta] {
            let c = ref_basemul(a, b, z);
            let args = [a[0], a[1], b[0], b[1], z].map(|x| int(i128::from(x)));
            assert_eq!(
                call("kyber_basemul", args.to_vec()),
                EvalValue::Tuple(vec![int(c[0].into()), int(c[1].into())]),
                "basemul({a:?}, {b:?}, {z})"
            );
        }
    }
}

fn check_kyber_mul(a: &[i16; 256], b: &[i16; 256]) {
    let (fa, fb) = (ref_poly_ntt(*a), ref_poly_ntt(*b));
    let mut want = ref_poly_basemul(&fa, &fb);
    let got = to_vec(call(
        "kyber_poly_basemul",
        vec![array(&wide(&fa)), array(&wide(&fb))],
    ));
    assert_eq!(got, wide(&want), "poly_basemul_montgomery");
    ref_invntt(&mut want);
    let product = to_vec(call(
        "kyber_poly_mul",
        vec![array(&wide(a)), array(&wide(b))],
    ));
    assert_eq!(
        product,
        wide(&want),
        "representatives differ from the reference"
    );
    assert_eq!(
        mod_q(&product, Q),
        schoolbook(&wide(a), &wide(b), Q),
        "a * b"
    );
}

#[test]
fn kyber_poly_mul_matches_reference_and_schoolbook() {
    let inputs = kyber_inputs();
    for (i, a) in inputs.iter().enumerate() {
        check_kyber_mul(a, &inputs[(i + 1) % inputs.len()]);
        check_kyber_mul(a, a);
    }
}

/// The compiled backend at `i64` with trapping arithmetic reproduces the reference too.
#[test]
fn kyber_compiled_matches_reference() {
    let inputs = kyber_inputs();
    let mut body = String::new();
    for (i, a) in inputs.iter().enumerate() {
        let b = &inputs[(i + 1) % inputs.len()];
        let mut forward = *a;
        ref_ntt(&mut forward);
        let mut product = ref_poly_basemul(&ref_poly_ntt(*a), &ref_poly_ntt(*b));
        ref_invntt(&mut product);
        body.push_str(&format!(
            "assert_eq!(kyber_ntt(vec!{a:?}), vec!{forward:?});\n\
             assert_eq!(kyber_poly_mul(vec!{a:?}, vec!{b:?}), vec!{product:?});\n"
        ));
    }
    run_compiled("kyber", &body);
}

fn kyber_poly() -> impl Strategy<Value = [i16; 256]> {
    proptest::collection::vec(-3328i16..=3328, 256).prop_map(|v| v.try_into().unwrap())
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(12))]

    #[test]
    fn differential_kyber_ntt(a in kyber_poly(), b in kyber_poly()) {
        check_kyber_transforms(&a);
        check_kyber_mul(&a, &b);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn differential_poly_mul_ntt(
        pair in (0u32..=5).prop_flat_map(|log_n| {
            let coefficients = || proptest::collection::vec(0i128..3329, 1usize << log_n);
            (coefficients(), coefficients())
        }),
    ) {
        check_poly_mul(Q, &pair.0, &pair.1);
    }
}
