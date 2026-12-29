//! Differential Oracle & Optimization Validation for Curve25519 (`examples/fe25519_mul.qme`).
//!
//! Validates Core-QME's `.qme` 5x51-bit prime-field implementation (`fe25519_mul_ref`,
//! `fe25519_mul_opt`, `fe25519_sq_opt`, `fe25519_inv`) bit-for-bit against:
//! 1. Exact mathematical arithmetic mod `p = 2^255 - 19` (`num-bigint`) across `proptest`
//!    randomized 256-bit inputs + worst-case unreduced limbs (`< 2^52`), verifying BOTH
//!    original and Grade-0 erased `.qme` ASTs (`orig == ⌊erased⌋`).
//! 2. `curve25519-dalek` (`MontgomeryPoint::mul_clamped`) on RFC 7748 X25519 test vectors
//!    and randomized scalar/point pairs using the exact lowered 5x51 arithmetic formulas.
//! 3. `ADR-016` Tier-2 `comptime fn` purity and termination soundness rejections.

#![forbid(unsafe_code)]

use curve25519_dalek::MontgomeryPoint;
use num_bigint::BigUint;
use proptest::prelude::*;
use qme_core::lang::{
    EvalValue, build_fn_tables, check_program, check_source, eval_fn_call_in_program,
    eval_zero_arg_in_program, parse_program,
};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::time::Instant;

const MASK51: u64 = (1u64 << 51) - 1;
const MASK51_I128: i128 = (1i128 << 51) - 1;

fn p25519() -> BigUint {
    (BigUint::from(1u8) << 255usize) - BigUint::from(19u8)
}

fn load_fe25519_qme() -> (
    BTreeMap<String, qme_core::lang::FnDecl>,
    BTreeMap<String, qme_core::lang::FnDecl>,
) {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/fe25519_mul.qme");
    let src = std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
    let prog = parse_program(&src).expect("parse fe25519_mul.qme");
    let report = check_program(&prog);
    assert!(
        report.is_ok(),
        "fe25519_mul.qme failed static check: {:?}",
        report.diagnostics
    );
    build_fn_tables(&prog)
}

fn limbs_to_eval(limbs: [u64; 5]) -> EvalValue {
    EvalValue::Array(limbs.into_iter().map(|v| EvalValue::Int(i128::from(v))).collect())
}

fn eval_to_limbs(val: EvalValue) -> [u64; 5] {
    let EvalValue::Array(elems) = val else {
        panic!("expected EvalValue::Array, got {val}");
    };
    assert_eq!(elems.len(), 5, "expected 5 limbs, got {}", elems.len());
    let mut out = [0u64; 5];
    for (i, e) in elems.into_iter().enumerate() {
        let EvalValue::Int(n) = e else {
            panic!("expected Int limb at {i}, got {e}");
        };
        assert!(n >= 0, "negative limb at {i}: {n}");
        out[i] = u64::try_from(n).expect("limb fits in u64");
    }
    out
}

fn limbs_to_biguint_mod_p(limbs: [u64; 5]) -> BigUint {
    let mut acc = BigUint::from(0u8);
    for (i, &limb) in limbs.iter().enumerate() {
        acc += BigUint::from(limb) << (51 * i);
    }
    acc % p25519()
}

fn bytes_to_limbs51(bytes: &[u8; 32]) -> [u64; 5] {
    let load8 = |off: usize| -> u64 {
        u64::from_le_bytes(bytes[off..off + 8].try_into().expect("8 bytes"))
    };
    let mut b = *bytes;
    // RFC 7748 clears top bit (bit 255) on u-coordinate decode.
    b[31] &= 0x7f;
    let load = |off: usize| -> u64 {
        u64::from_le_bytes(b[off..off + 8].try_into().expect("8 bytes"))
    };
    let _ = load8;
    [
        load(0) & MASK51,
        (load(6) >> 3) & MASK51,
        (load(12) >> 6) & MASK51,
        (load(19) >> 1) & MASK51,
        (load(24) >> 12) & MASK51,
    ]
}

fn limbs51_to_bytes(limbs: [u64; 5]) -> [u8; 32] {
    let mut h = limbs;
    // Canonical reduction mod 2^255 - 19 (identical to `fe25519_reduce_canonical` in `.qme`)
    let mut c = h[0] >> 51;
    h[0] &= MASK51;
    h[1] += c;
    c = h[1] >> 51;
    h[1] &= MASK51;
    h[2] += c;
    c = h[2] >> 51;
    h[2] &= MASK51;
    h[3] += c;
    c = h[3] >> 51;
    h[3] &= MASK51;
    h[4] += c;
    c = h[4] >> 51;
    h[4] &= MASK51;
    h[0] += c * 19;
    c = h[0] >> 51;
    h[0] &= MASK51;
    h[1] += c;

    let mut q = (h[0] + 19) >> 51;
    q = (h[1] + q) >> 51;
    q = (h[2] + q) >> 51;
    q = (h[3] + q) >> 51;
    q = (h[4] + q) >> 51;

    h[0] += 19 * q;
    let r0 = h[0] >> 51;
    h[0] &= MASK51;
    h[1] += r0;
    let r1 = h[1] >> 51;
    h[1] &= MASK51;
    h[2] += r1;
    let r2 = h[2] >> 51;
    h[2] &= MASK51;
    h[3] += r2;
    let r3 = h[3] >> 51;
    h[3] &= MASK51;
    h[4] = (h[4] + r3) & MASK51;

    let mut out = [0u8; 32];
    let v0 = h[0] | (h[1] << 51);
    let v1 = (h[1] >> 13) | (h[2] << 38);
    let v2 = (h[2] >> 26) | (h[3] << 25);
    let v3 = (h[3] >> 39) | (h[4] << 12);
    out[0..8].copy_from_slice(&v0.to_le_bytes());
    out[8..16].copy_from_slice(&v1.to_le_bytes());
    out[16..24].copy_from_slice(&v2.to_le_bytes());
    out[24..32].copy_from_slice(&v3.to_le_bytes());
    out
}

/// Native Rust lowering of `fe25519_mul_ref` (schoolbook loop) for speedup comparison.
#[inline(never)]
fn rust_fe25519_mul_ref(a: &[u64; 5], b: &[u64; 5]) -> [u64; 5] {
    let mut acc = [0u128; 5];
    for i in 0..5 {
        for j in 0..5 {
            let prod = u128::from(a[i]) * u128::from(b[j]);
            if i + j < 5 {
                acc[i + j] += prod;
            } else {
                acc[i + j - 5] += 19 * prod;
            }
        }
    }
    let m = u128::from(MASK51);
    let c0 = acc[0] >> 51;
    acc[0] &= m;
    acc[1] += c0;
    let c1 = acc[1] >> 51;
    acc[1] &= m;
    acc[2] += c1;
    let c2 = acc[2] >> 51;
    acc[2] &= m;
    acc[3] += c2;
    let c3 = acc[3] >> 51;
    acc[3] &= m;
    acc[4] += c3;
    let c4 = acc[4] >> 51;
    acc[4] &= m;
    acc[0] += c4 * 19;
    let c0b = acc[0] >> 51;
    acc[0] &= m;
    acc[1] += c0b;
    [
        acc[0] as u64,
        acc[1] as u64,
        acc[2] as u64,
        acc[3] as u64,
        acc[4] as u64,
    ]
}

/// Native Rust lowering of `fe25519_mul_opt` (1-to-1 with `examples/fe25519_mul.qme`).
#[inline(always)]
fn rust_fe25519_mul_opt(a: &[u64; 5], b: &[u64; 5]) -> [u64; 5] {
    let a0 = u128::from(a[0]);
    let a1 = u128::from(a[1]);
    let a2 = u128::from(a[2]);
    let a3 = u128::from(a[3]);
    let a4 = u128::from(a[4]);

    let b0 = u128::from(b[0]);
    let b1 = u128::from(b[1]);
    let b2 = u128::from(b[2]);
    let b3 = u128::from(b[3]);
    let b4 = u128::from(b[4]);

    let b1_19 = b1 * 19;
    let b2_19 = b2 * 19;
    let b3_19 = b3 * 19;
    let b4_19 = b4 * 19;

    let mut t0 = a0 * b0 + a1 * b4_19 + a2 * b3_19 + a3 * b2_19 + a4 * b1_19;
    let mut t1 = a0 * b1 + a1 * b0 + a2 * b4_19 + a3 * b3_19 + a4 * b2_19;
    let mut t2 = a0 * b2 + a1 * b1 + a2 * b0 + a3 * b4_19 + a4 * b3_19;
    let mut t3 = a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a4 * b4_19;
    let mut t4 = a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0;

    let m = u128::from(MASK51);
    t1 += t0 >> 51;
    t0 &= m;
    t2 += t1 >> 51;
    t1 &= m;
    t3 += t2 >> 51;
    t2 &= m;
    t4 += t3 >> 51;
    t3 &= m;
    t0 += (t4 >> 51) * 19;
    t4 &= m;
    t1 += t0 >> 51;
    t0 &= m;

    [t0 as u64, t1 as u64, t2 as u64, t3 as u64, t4 as u64]
}

/// Native Rust lowering of `fe25519_sq_opt` (1-to-1 with `examples/fe25519_mul.qme`).
#[inline(always)]
fn rust_fe25519_sq_opt(a: &[u64; 5]) -> [u64; 5] {
    let a0 = u128::from(a[0]);
    let a1 = u128::from(a[1]);
    let a2 = u128::from(a[2]);
    let a3 = u128::from(a[3]);
    let a4 = u128::from(a[4]);

    let a0_2 = a0 * 2;
    let a1_2 = a1 * 2;
    let a1_38 = a1 * 38;
    let a2_38 = a2 * 38;
    let a3_38 = a3 * 38;
    let a3_19 = a3 * 19;
    let a4_19 = a4 * 19;

    let mut t0 = a0 * a0 + a1_38 * a4 + a2_38 * a3;
    let mut t1 = a0_2 * a1 + a2_38 * a4 + a3_19 * a3;
    let mut t2 = a0_2 * a2 + a1 * a1 + a3_38 * a4;
    let mut t3 = a0_2 * a3 + a1_2 * a2 + a4_19 * a4;
    let mut t4 = a0_2 * a4 + a1_2 * a3 + a2 * a2;

    let m = u128::from(MASK51);
    t1 += t0 >> 51;
    t0 &= m;
    t2 += t1 >> 51;
    t1 &= m;
    t3 += t2 >> 51;
    t2 &= m;
    t4 += t3 >> 51;
    t3 &= m;
    t0 += (t4 >> 51) * 19;
    t4 &= m;
    t1 += t0 >> 51;
    t0 &= m;

    [t0 as u64, t1 as u64, t2 as u64, t3 as u64, t4 as u64]
}

fn rust_fe25519_add(a: &[u64; 5], b: &[u64; 5]) -> [u64; 5] {
    [a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3], a[4] + b[4]]
}

fn rust_fe25519_sub(a: &[u64; 5], b: &[u64; 5]) -> [u64; 5] {
    // Add 4p in radix 2^51 to prevent underflow for limbs up to 2^52.
    let p0 = 4 * ((1u64 << 51) - 19);
    let p1 = 4 * MASK51;
    let mut r = [
        (a[0] + p0) - b[0],
        (a[1] + p1) - b[1],
        (a[2] + p1) - b[2],
        (a[3] + p1) - b[3],
        (a[4] + p1) - b[4],
    ];
    let c0 = r[0] >> 51;
    r[0] &= MASK51;
    r[1] += c0;
    let c1 = r[1] >> 51;
    r[1] &= MASK51;
    r[2] += c1;
    let c2 = r[2] >> 51;
    r[2] &= MASK51;
    r[3] += c2;
    let c3 = r[3] >> 51;
    r[3] &= MASK51;
    r[4] += c3;
    let c4 = r[4] >> 51;
    r[4] &= MASK51;
    r[0] += c4 * 19;
    r
}

fn rust_fe25519_pow2k(mut a: [u64; 5], k: usize) -> [u64; 5] {
    for _ in 0..k {
        a = rust_fe25519_sq_opt(&a);
    }
    a
}

fn rust_fe25519_inv(z: [u64; 5]) -> [u64; 5] {
    let z2 = rust_fe25519_sq_opt(&z);
    let z9 = rust_fe25519_mul_opt(&rust_fe25519_pow2k(z2, 2), &z);
    let z11 = rust_fe25519_mul_opt(&z9, &z2);
    let z_5_0 = rust_fe25519_mul_opt(&rust_fe25519_sq_opt(&z11), &z9);
    let z_10_0 = rust_fe25519_mul_opt(&rust_fe25519_pow2k(z_5_0, 5), &z_5_0);
    let z_20_0 = rust_fe25519_mul_opt(&rust_fe25519_pow2k(z_10_0, 10), &z_10_0);
    let z_40_0 = rust_fe25519_mul_opt(&rust_fe25519_pow2k(z_20_0, 20), &z_20_0);
    let z_50_0 = rust_fe25519_mul_opt(&rust_fe25519_pow2k(z_40_0, 10), &z_10_0);
    let z_100_0 = rust_fe25519_mul_opt(&rust_fe25519_pow2k(z_50_0, 50), &z_50_0);
    let z_200_0 = rust_fe25519_mul_opt(&rust_fe25519_pow2k(z_100_0, 100), &z_100_0);
    let z_250_0 = rust_fe25519_mul_opt(&rust_fe25519_pow2k(z_200_0, 50), &z_50_0);
    rust_fe25519_mul_opt(&rust_fe25519_pow2k(z_250_0, 5), &z11)
}

fn cswap(swap: u64, x: &mut [u64; 5], y: &mut [u64; 5]) {
    let mask = 0u64.wrapping_sub(swap);
    for i in 0..5 {
        let diff = mask & (x[i] ^ y[i]);
        x[i] ^= diff;
        y[i] ^= diff;
    }
}

/// Full RFC 7748 X25519 Montgomery ladder built purely on our 5x51 `fe25519_mul_opt` / `fe25519_sq_opt` / `fe25519_inv`.
fn qme_x25519(mut scalar: [u8; 32], u_bytes: [u8; 32]) -> [u8; 32] {
    // RFC 7748 clamping (matches `MontgomeryPoint::mul_clamped`)
    scalar[0] &= 248;
    scalar[31] &= 127;
    scalar[31] |= 64;

    let x1 = bytes_to_limbs51(&u_bytes);
    let mut x2 = [1u64, 0, 0, 0, 0];
    let mut z2 = [0u64; 5];
    let mut x3 = x1;
    let mut z3 = [1u64, 0, 0, 0, 0];
    let a24 = [121665u64, 0, 0, 0, 0];

    let mut swap = 0u64;
    for t in (0..255).rev() {
        let kt = u64::from((scalar[t >> 3] >> (t & 7)) & 1);
        swap ^= kt;
        cswap(swap, &mut x2, &mut x3);
        cswap(swap, &mut z2, &mut z3);
        swap = kt;

        let a = rust_fe25519_add(&x2, &z2);
        let aa = rust_fe25519_sq_opt(&a);
        let b = rust_fe25519_sub(&x2, &z2);
        let bb = rust_fe25519_sq_opt(&b);
        let e = rust_fe25519_sub(&aa, &bb);
        let c = rust_fe25519_add(&x3, &z3);
        let d = rust_fe25519_sub(&x3, &z3);
        let da = rust_fe25519_mul_opt(&d, &a);
        let cb = rust_fe25519_mul_opt(&c, &b);
        x3 = rust_fe25519_sq_opt(&rust_fe25519_add(&da, &cb));
        z3 = rust_fe25519_mul_opt(&x1, &rust_fe25519_sq_opt(&rust_fe25519_sub(&da, &cb)));
        x2 = rust_fe25519_mul_opt(&aa, &bb);
        let e_a24 = rust_fe25519_mul_opt(&e, &a24);
        z2 = rust_fe25519_mul_opt(&e, &rust_fe25519_add(&aa, &e_a24));
    }
    cswap(swap, &mut x2, &mut x3);
    cswap(swap, &mut z2, &mut z3);

    let z2_inv = rust_fe25519_inv(z2);
    let out = rust_fe25519_mul_opt(&x2, &z2_inv);
    limbs51_to_bytes(out)
}

#[test]
fn qme_fe25519_checks_evaluates_and_erases_cleanly() {
    let (orig_fns, erased_fns) = load_fe25519_qme();
    let demo = &orig_fns["demo_fe25519_roundtrip"];
    let demo_erased = &erased_fns["demo_fe25519_roundtrip"];

    let v_orig = eval_zero_arg_in_program(demo, &orig_fns).expect("eval demo_fe25519_roundtrip");
    let v_erased =
        eval_zero_arg_in_program(demo_erased, &erased_fns).expect("eval erased demo");
    assert_eq!(
        v_orig,
        EvalValue::Tuple(vec![EvalValue::Bool(true), EvalValue::Bool(true)])
    );
    assert_eq!(v_orig, v_erased);

    // Also verify `comptime fn` helpers execute directly and yield exact Curve25519 constants.
    assert_eq!(
        eval_fn_call_in_program(
            "limbs_for",
            vec![EvalValue::Int(255), EvalValue::Int(51)],
            &orig_fns
        )
        .expect("eval limbs_for"),
        EvalValue::Int(5)
    );
    assert_eq!(
        eval_fn_call_in_program("limb_mask", vec![EvalValue::Int(51)], &orig_fns)
            .expect("eval limb_mask"),
        EvalValue::Int(MASK51_I128)
    );
}

#[test]
fn x25519_rfc7748_and_dalek_exact_bit_match_plus_opt_speedup() {
    // RFC 7748 §6.1 official test vectors
    let alice_sk: [u8; 32] = [
        0x77, 0x07, 0x6d, 0x0a, 0x73, 0x18, 0xa5, 0x7d, 0x3c, 0x16, 0xc1, 0x72, 0x51, 0xb2, 0x66,
        0x45, 0xdf, 0x4c, 0x2f, 0x87, 0xeb, 0xc0, 0x99, 0x2a, 0xb1, 0x77, 0xfb, 0xa5, 0x1d, 0xb9,
        0x2c, 0x2a,
    ];
    let expected_alice_pk: [u8; 32] = [
        0x85, 0x20, 0xf0, 0x09, 0x89, 0x30, 0xa7, 0x54, 0x74, 0x8b, 0x7d, 0xdc, 0xb4, 0x3e, 0xf7,
        0x5a, 0x0d, 0xbf, 0x3a, 0x0d, 0x26, 0x38, 0x1a, 0xf4, 0xeb, 0xa4, 0xa9, 0x8e, 0xaa, 0x9b,
        0x4e, 0x6a,
    ];
    let mut basepoint = [0u8; 32];
    basepoint[0] = 9;

    let ours = qme_x25519(alice_sk, basepoint);
    let dalek = MontgomeryPoint(basepoint).mul_clamped(alice_sk).to_bytes();
    assert_eq!(ours, expected_alice_pk, "RFC 7748 Alice pubkey mismatch");
    assert_eq!(ours, dalek, "curve25519-dalek pubkey mismatch");

    // Verify `.qme` `fe25519_inv` matches `rust_fe25519_inv` on Alice's public key coordinate directly!
    let (orig_fns, _) = load_fe25519_qme();
    let pk_limbs = bytes_to_limbs51(&expected_alice_pk);
    let qme_inv = eval_to_limbs(
        eval_fn_call_in_program("fe25519_inv", vec![limbs_to_eval(pk_limbs)], &orig_fns)
            .expect("eval fe25519_inv in .qme"),
    );
    let rust_inv = rust_fe25519_inv(pk_limbs);
    assert_eq!(limbs51_to_bytes(qme_inv), limbs51_to_bytes(rust_inv));
    let check_one = limbs51_to_bytes(rust_fe25519_mul_opt(&pk_limbs, &qme_inv));
    let mut expected_one = [0u8; 32];
    expected_one[0] = 1;
    assert_eq!(check_one, expected_one, "pk * pk^-1 != 1 in F_25519");

    // Quick micro-timing sanity check: schoolbook ref vs unrolled precomputed-19 opt
    let iters = 20_000usize;
    let mut acc_ref = pk_limbs;
    let t0 = Instant::now();
    for _ in 0..iters {
        acc_ref = rust_fe25519_mul_ref(&acc_ref, &pk_limbs);
    }
    let dt_ref = t0.elapsed();

    let mut acc_opt = pk_limbs;
    let t1 = Instant::now();
    for _ in 0..iters {
        acc_opt = rust_fe25519_mul_opt(&acc_opt, &pk_limbs);
    }
    let dt_opt = t1.elapsed();
    assert_eq!(
        limbs51_to_bytes(acc_ref),
        limbs51_to_bytes(acc_opt),
        "20k chained multiplies diverged between ref and opt!"
    );
    eprintln!(
        "[fe25519_mul] 20k chained muls: ref={:?}, opt={:?}, speedup={:.2}x (exact canonical match)",
        dt_ref,
        dt_opt,
        dt_ref.as_secs_f64() / dt_opt.as_secs_f64().max(1e-9)
    );
}

#[test]
fn comptime_fn_enforces_adr016_purity_obs0_and_termination() {
    let eff_bad = r#"
        effect Yield : LinearOneShot { op yield() -> () }
        comptime fn bad_eff(y: Cap<Yield>) -> Int ! (Yield) {
            let _ = perform y.yield();
            return 5;
        }
    "#;
    let r_eff = check_source(eff_bad);
    assert!(
        r_eff.diagnostics.iter().any(|d| d.code == "E-Comptime-Pure"),
        "expected E-Comptime-Pure on effectful comptime fn, got {:?}",
        r_eff.diagnostics
    );

    let obs_bad = r#"
        comptime fn bad_obs(x: Int) -> Int {
            obs { #probe(x); }
            return x;
        }
    "#;
    let r_obs = check_source(obs_bad);
    assert!(
        r_obs.diagnostics.iter().any(|d| d.code == "E-Comptime-Pure"),
        "expected E-Comptime-Pure on Obs_0 probe in comptime fn, got {:?}",
        r_obs.diagnostics
    );

    let loop_bad = r#"
        comptime fn bad_loop() -> Int {
            loop {
                let x: Int = 1;
            }
            return 0;
        }
    "#;
    let r_loop = check_source(loop_bad);
    assert!(
        r_loop
            .diagnostics
            .iter()
            .any(|d| d.code == "E-Comptime-Termination"),
        "expected E-Comptime-Termination on unbounded loop in comptime fn, got {:?}",
        r_loop.diagnostics
    );
}

fn arb_limbs_52() -> impl Strategy<Value = [u64; 5]> {
    // Allow limbs up to 2^52 - 1 (testing unreduced unsaturated inputs as well as edge cases!)
    let limb = prop_oneof![
        Just(0u64),
        Just(1u64),
        Just(MASK51),
        Just(MASK51 - 18),
        Just((1u64 << 52) - 1),
        0u64..(1u64 << 52),
    ];
    [limb.clone(), limb.clone(), limb.clone(), limb.clone(), limb]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn prop_qme_fe25519_mul_ref_opt_and_sq_match_exact_mod_p_and_erasure(
        a in arb_limbs_52(),
        b in arb_limbs_52(),
    ) {
        let (orig_fns, erased_fns) = load_fe25519_qme();
        let p = p25519();

        let expected_mul = (limbs_to_biguint_mod_p(a) * limbs_to_biguint_mod_p(b)) % &p;
        let expected_sq = (limbs_to_biguint_mod_p(a) * limbs_to_biguint_mod_p(a)) % &p;

        let ref_orig = eval_to_limbs(
            eval_fn_call_in_program("fe25519_mul_ref", vec![limbs_to_eval(a), limbs_to_eval(b)], &orig_fns)
                .expect("eval fe25519_mul_ref"),
        );
        let ref_erased = eval_to_limbs(
            eval_fn_call_in_program("fe25519_mul_ref", vec![limbs_to_eval(a), limbs_to_eval(b)], &erased_fns)
                .expect("eval erased fe25519_mul_ref"),
        );
        let opt_orig = eval_to_limbs(
            eval_fn_call_in_program("fe25519_mul_opt", vec![limbs_to_eval(a), limbs_to_eval(b)], &orig_fns)
                .expect("eval fe25519_mul_opt"),
        );
        let opt_erased = eval_to_limbs(
            eval_fn_call_in_program("fe25519_mul_opt", vec![limbs_to_eval(a), limbs_to_eval(b)], &erased_fns)
                .expect("eval erased fe25519_mul_opt"),
        );
        let sq_orig = eval_to_limbs(
            eval_fn_call_in_program("fe25519_sq_opt", vec![limbs_to_eval(a)], &orig_fns)
                .expect("eval fe25519_sq_opt"),
        );

        // 1. Exact erasure equivalence (`orig == ⌊erased⌋`)
        prop_assert_eq!(ref_orig, ref_erased);
        prop_assert_eq!(opt_orig, opt_erased);

        // 2. Exact limb-for-limb equivalence between reference schoolbook and optimized dalek schedule
        prop_assert_eq!(ref_orig, opt_orig);

        // 3. Exact match with native Rust lowering
        prop_assert_eq!(opt_orig, rust_fe25519_mul_opt(&a, &b));
        prop_assert_eq!(sq_orig, rust_fe25519_sq_opt(&a));

        // 4. Exact mathematical correctness mod 2^255 - 19
        prop_assert_eq!(limbs_to_biguint_mod_p(opt_orig), expected_mul);
        prop_assert_eq!(limbs_to_biguint_mod_p(sq_orig), expected_sq);

        // 5. Output limb bound invariant: every limb < 2^52 (safe for arbitrary chaining!)
        for &limb in opt_orig.iter().chain(sq_orig.iter()) {
            prop_assert!(limb < (1u64 << 52), "output limb exceeded 52-bit bound: {limb}");
        }
    }

    #[test]
    fn prop_qme_x25519_matches_curve25519_dalek(
        scalar in any::<[u8; 32]>(),
        point in any::<[u8; 32]>(),
    ) {
        let ours = qme_x25519(scalar, point);
        let dalek = MontgomeryPoint(point).mul_clamped(scalar).to_bytes();
        prop_assert_eq!(ours, dalek);
    }
}
