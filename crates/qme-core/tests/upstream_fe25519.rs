//! Field element tests ported from `curve25519-dalek`, run against
//! `examples/fe25519_mul.qme`.
//!
//! Upstream: <https://github.com/dalek-cryptography/curve25519-dalek>,
//! crate version 4.1.4, `curve25519-dalek/src/field.rs`, `mod test`.
//! Licence: BSD-3-Clause, Copyright (c) 2016-2021 isis agora lovecruft,
//! Copyright (c) 2016-2021 Henry de Valence. Byte constants are verbatim.
//!
//! Each ported test keeps its upstream name and runs on all three radices.
//! Every value under test is computed by the QME program. `assert_fe_eq`
//! checks both QME's own constant-time equality and QME's canonical encoding.
//! The differential property tests use `num-bigint` mod `2^255 - 19` as the
//! reference for the operations added to the example.

#![forbid(unsafe_code)]

use num_bigint::BigUint;
use proptest::prelude::*;
use qme_core::codegen_rust::{IntWidth, OverflowMode, RustCodegenOptions, emit_rust_binary_source};
use qme_core::lang::{
    EvalValue, FnDecl, build_fn_tables, check_program, eval_fn_call_in_program,
    eval_zero_arg_in_program, parse_program,
};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;
use std::sync::OnceLock;

const RADICES: [&[u32]; 3] = [
    &[51, 51, 51, 51, 51],
    &[26, 25, 26, 25, 26, 25, 26, 25, 26, 25],
    &[43, 42, 43, 42, 43, 42],
];

/// Random element a of GF(2^255-19), from Sage.
const A_BYTES: [u8; 32] = [
    0x04, 0xfe, 0xdf, 0x98, 0xa7, 0xfa, 0x0a, 0x68, 0x84, 0x92, 0xbd, 0x59, 0x08, 0x07, 0xa7, 0x03,
    0x9e, 0xd1, 0xf6, 0xf2, 0xe1, 0xd9, 0xe2, 0xa4, 0xa4, 0x51, 0x47, 0x36, 0xf3, 0xc3, 0xa9, 0x17,
];
/// Byte representation of a**2.
const ASQ_BYTES: [u8; 32] = [
    0x75, 0x97, 0x24, 0x9e, 0xe6, 0x06, 0xfe, 0xab, 0x24, 0x04, 0x56, 0x68, 0x07, 0x91, 0x2d, 0x5d,
    0x0b, 0x0f, 0x3f, 0x1c, 0xb2, 0x6e, 0xf2, 0xe2, 0x63, 0x9c, 0x12, 0xba, 0x73, 0x0b, 0xe3, 0x62,
];
/// Byte representation of 1/a.
const AINV_BYTES: [u8; 32] = [
    0x96, 0x1b, 0xcd, 0x8d, 0x4d, 0x5e, 0xa2, 0x3a, 0xe9, 0x36, 0x37, 0x93, 0xdb, 0x7b, 0x4d, 0x70,
    0xb8, 0x0d, 0xc0, 0x55, 0xd0, 0x4c, 0x1d, 0x7b, 0x90, 0x71, 0xd8, 0xe9, 0xb6, 0x18, 0xe6, 0x30,
];
/// Byte representation of a^((p-5)/8).
const AP58_BYTES: [u8; 32] = [
    0x6a, 0x4f, 0x24, 0x89, 0x1f, 0x57, 0x60, 0x36, 0xd0, 0xbe, 0x12, 0x3c, 0x8f, 0xf5, 0xb1, 0x59,
    0xe0, 0xf0, 0xb8, 0x1b, 0x20, 0xd2, 0xb5, 0x1f, 0x15, 0x21, 0xf9, 0xe3, 0xe1, 0x61, 0x21, 0x55,
];
/// Notice that the last element has the high bit set, which should be ignored.
const B_BYTES: [u8; 32] = [
    113, 191, 169, 143, 91, 234, 121, 15, 241, 131, 217, 36, 230, 101, 92, 234, 8, 208, 170, 251,
    97, 127, 70, 210, 58, 23, 166, 87, 240, 169, 184, 178,
];

// ---------------------------------------------------------------------------
// QME program access
// ---------------------------------------------------------------------------

fn example_source() -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/fe25519_mul.qme");
    std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()))
}

fn checked_fns(src: &str) -> BTreeMap<String, FnDecl> {
    let prog = parse_program(src).expect("parse");
    let report = check_program(&prog);
    assert!(report.is_ok(), "static check: {:?}", report.diagnostics);
    build_fn_tables(&prog).0
}

fn fns() -> &'static BTreeMap<String, FnDecl> {
    static FNS: OnceLock<BTreeMap<String, FnDecl>> = OnceLock::new();
    FNS.get_or_init(|| checked_fns(&example_source()))
}

fn call(name: &str, args: Vec<EvalValue>) -> EvalValue {
    eval_fn_call_in_program(name, args, fns()).unwrap_or_else(|e| panic!("eval {name}: {e}"))
}

fn int(v: i128) -> EvalValue {
    EvalValue::Int(v)
}

fn array(vals: impl IntoIterator<Item = i128>) -> EvalValue {
    EvalValue::Array(vals.into_iter().map(EvalValue::Int).collect())
}

fn ints(v: &EvalValue) -> Vec<i128> {
    let EvalValue::Array(elems) = v else {
        panic!("expected array, got {v}");
    };
    elems.iter().map(as_int).collect()
}

fn as_int(v: &EvalValue) -> i128 {
    match v {
        EvalValue::Int(n) => *n,
        other => panic!("expected Int, got {other}"),
    }
}

/// The QME field API at one radix.
#[derive(Clone, Copy)]
struct Field(&'static [u32]);

impl Field {
    fn radix(self) -> EvalValue {
        array(self.0.iter().map(|&w| i128::from(w)))
    }
    fn op(self, name: &str, rest: &[&EvalValue]) -> EvalValue {
        let mut args = vec![self.radix()];
        args.extend(rest.iter().map(|&v| v.clone()));
        call(name, args)
    }
    fn decode(self, b: &[u8; 32]) -> EvalValue {
        self.op(
            "fe25519_from_bytes",
            &[&array(b.iter().map(|&x| i128::from(x)))],
        )
    }
    fn as_bytes(self, a: &EvalValue) -> [u8; 32] {
        let out = ints(&self.op("fe25519_as_bytes", &[a]));
        assert_eq!(out.len(), 32);
        std::array::from_fn(|i| u8::try_from(out[i]).expect("byte out of range"))
    }
    fn small(self, v: u8) -> EvalValue {
        let mut b = [0u8; 32];
        b[0] = v;
        self.decode(&b)
    }
    fn mul(self, a: &EvalValue, b: &EvalValue) -> EvalValue {
        self.op("fe25519_mul", &[a, b])
    }
    fn add(self, a: &EvalValue, b: &EvalValue) -> EvalValue {
        self.op("fe25519_add", &[a, b])
    }
    fn sub(self, a: &EvalValue, b: &EvalValue) -> EvalValue {
        self.op("fe25519_sub", &[a, b])
    }
    fn neg(self, a: &EvalValue) -> EvalValue {
        self.op("fe25519_neg", &[a])
    }
    fn square(self, a: &EvalValue) -> EvalValue {
        self.op("fe25519_sq", &[a])
    }
    fn square2(self, a: &EvalValue) -> EvalValue {
        self.op("fe25519_sq2", &[a])
    }
    fn invert(self, a: &EvalValue) -> EvalValue {
        self.op("fe25519_inv", &[a])
    }
    fn pow_p58(self, a: &EvalValue) -> EvalValue {
        self.op("fe25519_pow_p58", &[a])
    }
    fn ct_eq(self, a: &EvalValue, b: &EvalValue) -> bool {
        match as_int(&self.op("fe25519_ct_eq", &[a, b])) {
            0 => false,
            1 => true,
            other => panic!("ct_eq returned {other}"),
        }
    }
    fn is_negative(self, a: &EvalValue) -> i128 {
        as_int(&self.op("fe25519_is_negative", &[a]))
    }
    fn conditional_negate(self, a: &EvalValue, choice: i128) -> EvalValue {
        self.op("fe25519_conditional_negate", &[a, &int(choice)])
    }
    fn sqrt_ratio_i(self, u: &EvalValue, v: &EvalValue) -> (i128, EvalValue) {
        let EvalValue::Tuple(mut t) = self.op("fe25519_sqrt_ratio_i", &[u, v]) else {
            panic!("expected tuple");
        };
        let root = t.pop().expect("root");
        (as_int(&t[0]), root)
    }
    fn batch_invert(self, elems: &[EvalValue]) -> Vec<EvalValue> {
        let k = self.0.len();
        let flat = array(elems.iter().flat_map(ints));
        let n = int(elems.len() as i128);
        let out = ints(&self.op("fe25519_batch_invert", &[&flat, &n]));
        assert_eq!(out.len(), elems.len() * k);
        out.chunks(k).map(|c| array(c.iter().copied())).collect()
    }
    #[track_caller]
    fn assert_fe_eq(self, left: &EvalValue, right: &EvalValue) {
        assert_eq!(
            self.as_bytes(left),
            self.as_bytes(right),
            "radix {:?}",
            self.0
        );
        assert!(self.ct_eq(left, right), "ct_eq, radix {:?}", self.0);
    }
}

fn each_radix(test: impl Fn(Field)) {
    for r in RADICES {
        test(Field(r));
    }
}

// ---------------------------------------------------------------------------
// Ported upstream tests
// ---------------------------------------------------------------------------

#[test]
fn a_mul_a_vs_a_squared_constant() {
    each_radix(|f| {
        let a = f.decode(&A_BYTES);
        let asq = f.decode(&ASQ_BYTES);
        f.assert_fe_eq(&asq, &f.mul(&a, &a));
    });
}

#[test]
fn a_square_vs_a_squared_constant() {
    each_radix(|f| {
        let a = f.decode(&A_BYTES);
        let asq = f.decode(&ASQ_BYTES);
        f.assert_fe_eq(&asq, &f.square(&a));
    });
}

#[test]
fn a_square2_vs_a_squared_constant() {
    each_radix(|f| {
        let a = f.decode(&A_BYTES);
        let asq = f.decode(&ASQ_BYTES);
        f.assert_fe_eq(&f.square2(&a), &f.add(&asq, &asq));
    });
}

#[test]
fn a_invert_vs_inverse_of_a_constant() {
    each_radix(|f| {
        let a = f.decode(&A_BYTES);
        let ainv = f.decode(&AINV_BYTES);
        let should_be_inverse = f.invert(&a);
        f.assert_fe_eq(&ainv, &should_be_inverse);
        f.assert_fe_eq(&f.small(1), &f.mul(&a, &should_be_inverse));
    });
}

#[test]
fn batch_invert_a_matches_nonbatched() {
    each_radix(|f| {
        let a = f.decode(&A_BYTES);
        let ap58 = f.decode(&AP58_BYTES);
        let asq = f.decode(&ASQ_BYTES);
        let ainv = f.decode(&AINV_BYTES);
        let a0 = f.sub(&a, &a);
        let a2 = f.add(&a, &a);
        let a_list = [a, ap58, asq, ainv, a0, a2];
        let ainv_list = f.batch_invert(&a_list);
        for i in 0..6 {
            f.assert_fe_eq(&f.invert(&a_list[i]), &ainv_list[i]);
        }
    });
}

#[test]
fn sqrt_ratio_behavior() {
    each_radix(|f| {
        let zero = f.small(0);
        let one = f.small(1);
        let i = f.op("fe25519_sqrt_m1", &[]);
        let two = f.add(&one, &one); // 2 is nonsquare mod p.
        let four = f.add(&two, &two); // 4 is square mod p.

        // 0/0 should return (1, 0) since u is 0
        let (choice, sqrt) = f.sqrt_ratio_i(&zero, &zero);
        assert_eq!(choice, 1);
        f.assert_fe_eq(&sqrt, &zero);
        assert_eq!(f.is_negative(&sqrt), 0);

        // 1/0 should return (0, 0) since v is 0, u is nonzero
        let (choice, sqrt) = f.sqrt_ratio_i(&one, &zero);
        assert_eq!(choice, 0);
        f.assert_fe_eq(&sqrt, &zero);
        assert_eq!(f.is_negative(&sqrt), 0);

        // 2/1 is nonsquare, so we expect (0, sqrt(i*2))
        let (choice, sqrt) = f.sqrt_ratio_i(&two, &one);
        assert_eq!(choice, 0);
        f.assert_fe_eq(&f.square(&sqrt), &f.mul(&two, &i));
        assert_eq!(f.is_negative(&sqrt), 0);

        // 4/1 is square, so we expect (1, sqrt(4))
        let (choice, sqrt) = f.sqrt_ratio_i(&four, &one);
        assert_eq!(choice, 1);
        f.assert_fe_eq(&f.square(&sqrt), &four);
        assert_eq!(f.is_negative(&sqrt), 0);

        // 1/4 is square, so we expect (1, 1/sqrt(4))
        let (choice, sqrt) = f.sqrt_ratio_i(&one, &four);
        assert_eq!(choice, 1);
        f.assert_fe_eq(&f.mul(&f.square(&sqrt), &four), &one);
        assert_eq!(f.is_negative(&sqrt), 0);
    });
}

#[test]
fn a_p58_vs_ap58_constant() {
    each_radix(|f| {
        let a = f.decode(&A_BYTES);
        let ap58 = f.decode(&AP58_BYTES);
        f.assert_fe_eq(&ap58, &f.pow_p58(&a));
    });
}

#[test]
fn equality() {
    each_radix(|f| {
        let a = f.decode(&A_BYTES);
        let ainv = f.decode(&AINV_BYTES);
        assert!(f.ct_eq(&a, &a));
        assert!(!f.ct_eq(&a, &ainv));
    });
}

#[test]
fn from_bytes_highbit_is_ignored() {
    each_radix(|f| {
        let mut cleared_bytes = B_BYTES;
        cleared_bytes[31] &= 127u8;
        let with_highbit_set = f.decode(&B_BYTES);
        let without_highbit_set = f.decode(&cleared_bytes);
        f.assert_fe_eq(&without_highbit_set, &with_highbit_set);
    });
}

#[test]
fn conditional_negate() {
    each_radix(|f| {
        let one = f.small(1);
        // FieldElement::MINUS_ONE = p - 1.
        let mut minus_one_bytes = [0xffu8; 32];
        minus_one_bytes[0] = 0xec;
        minus_one_bytes[31] = 0x7f;
        let minus_one = f.decode(&minus_one_bytes);
        let mut x = one.clone();
        x = f.conditional_negate(&x, 1);
        f.assert_fe_eq(&x, &minus_one);
        x = f.conditional_negate(&x, 0);
        f.assert_fe_eq(&x, &minus_one);
        x = f.conditional_negate(&x, 1);
        f.assert_fe_eq(&x, &one);
    });
}

#[test]
fn encoding_is_canonical() {
    // Encode 1 wrongly as 1 + (2^255 - 19) = 2^255 - 18
    let mut one_encoded_wrongly_bytes = [0xffu8; 32];
    one_encoded_wrongly_bytes[0] = 0xee;
    one_encoded_wrongly_bytes[31] = 0x7f;
    each_radix(|f| {
        // Decode to a field element
        let one = f.decode(&one_encoded_wrongly_bytes);
        // .. then check that the encoding is correct
        let one_bytes = f.as_bytes(&one);
        assert_eq!(one_bytes[0], 1);
        for byte in &one_bytes[1..] {
            assert_eq!(*byte, 0);
        }
    });
}

#[test]
fn batch_invert_empty() {
    each_radix(|f| assert!(f.batch_invert(&[]).is_empty()));
}

// ---------------------------------------------------------------------------
// Differential tests against num-bigint
// ---------------------------------------------------------------------------

fn p() -> BigUint {
    (BigUint::from(1u8) << 255usize) - BigUint::from(19u8)
}

fn value(radix: &[u32], limbs: &EvalValue) -> BigUint {
    let limbs = ints(limbs);
    assert_eq!(limbs.len(), radix.len());
    let mut acc = BigUint::from(0u8);
    let mut shift = 0usize;
    for (limb, &w) in limbs.into_iter().zip(radix) {
        let limb = u128::try_from(limb).expect("limbs are non-negative");
        assert!(
            limb < (1u128 << (w + 1)),
            "limb {limb} out of bounds for width {w}"
        );
        acc += BigUint::from(limb) << shift;
        shift += w as usize;
    }
    acc % p()
}

fn bytes32(v: &BigUint) -> [u8; 32] {
    let raw = v.to_bytes_le();
    let mut out = [0u8; 32];
    out[..raw.len()].copy_from_slice(&raw);
    out
}

/// Arbitrary limbs over the whole permitted range `0..2^(w + 1)`, with the
/// extremes over-represented.
fn limbs(radix: &'static [u32], seeds: &[(u8, u64)]) -> EvalValue {
    array(radix.iter().zip(seeds).map(|(&w, &(kind, raw))| {
        let max = (1u64 << (w + 1)) - 1;
        i128::from(match kind % 4 {
            0 => max,
            1 => 0,
            _ => raw & max,
        })
    }))
}

fn reference_sqrt_ratio_i(u: &BigUint, v: &BigUint) -> (i128, BigUint) {
    let p = p();
    let one = BigUint::from(1u8);
    let neg = |x: &BigUint| (&p - x) % &p;
    let exp = |b: u32| BigUint::from(b);
    let i = BigUint::from(2u8).modpow(&((&p - &one) >> 2usize), &p);
    let v3 = v.modpow(&exp(3), &p);
    let v7 = v.modpow(&exp(7), &p);
    let mut r = (u * &v3) % &p * (u * &v7 % &p).modpow(&((&p - exp(5)) >> 3usize), &p) % &p;
    let check = v * &r % &p * &r % &p;
    let correct = check == *u;
    let flipped = check == neg(u);
    let flipped_i = check == neg(u) * &i % &p;
    if flipped || flipped_i {
        r = r * &i % &p;
    }
    if r.bit(0) {
        r = neg(&r);
    }
    (i128::from(correct || flipped), r)
}

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 12,
        failure_persistence: None,
        ..ProptestConfig::default()
    })]

    #[test]
    fn prop_ring_ops_and_comparisons_match_bigint(
        sa in prop::collection::vec((any::<u8>(), any::<u64>()), 10),
        sb in prop::collection::vec((any::<u8>(), any::<u64>()), 10),
    ) {
        for r in RADICES {
            let f = Field(r);
            let (a, b) = (limbs(r, &sa), limbs(r, &sb));
            let (x, y) = (value(r, &a), value(r, &b));
            let p = p();
            let neg_x = (&p - &x) % &p;
            prop_assert_eq!(value(r, &f.add(&a, &b)), (&x + &y) % &p);
            prop_assert_eq!(value(r, &f.sub(&a, &b)), (&x + &p - &y) % &p);
            prop_assert_eq!(value(r, &f.neg(&a)), neg_x.clone());
            prop_assert_eq!(value(r, &f.square2(&a)), &x * &x * 2u8 % &p);
            prop_assert_eq!(f.as_bytes(&a), bytes32(&x));
            prop_assert_eq!(f.ct_eq(&a, &b), x == y);
            prop_assert!(f.ct_eq(&a, &f.add(&a, &f.small(0))));
            prop_assert_eq!(f.is_negative(&a), i128::from(x.bit(0)));
            let pick0 = f.op("fe25519_select", &[&a, &b, &int(0)]);
            let pick1 = f.op("fe25519_select", &[&a, &b, &int(1)]);
            prop_assert_eq!(&pick0, &a);
            prop_assert_eq!(&pick1, &b);
            prop_assert_eq!(value(r, &f.conditional_negate(&a, 0)), x.clone());
            prop_assert_eq!(value(r, &f.conditional_negate(&a, 1)), neg_x);
        }
    }

    #[test]
    fn prop_byte_codec_matches_bigint(bytes in any::<[u8; 32]>()) {
        let mut cleared = bytes;
        cleared[31] &= 127;
        let expected = BigUint::from_bytes_le(&cleared);
        for r in RADICES {
            let f = Field(r);
            let a = f.decode(&bytes);
            prop_assert_eq!(value(r, &a), &expected % p());
            for (limb, &w) in ints(&a).into_iter().zip(r) {
                prop_assert!(limb < (1i128 << w));
            }
            prop_assert_eq!(f.as_bytes(&a), bytes32(&(&expected % p())));
        }
    }

    #[test]
    fn prop_exponentiations_and_sqrt_ratio_match_bigint(
        sa in prop::collection::vec((any::<u8>(), any::<u64>()), 10),
        sb in prop::collection::vec((any::<u8>(), any::<u64>()), 10),
    ) {
        for r in RADICES {
            let f = Field(r);
            let (a, b) = (limbs(r, &sa), limbs(r, &sb));
            let (u, v) = (value(r, &a), value(r, &b));
            let p = p();
            prop_assert_eq!(value(r, &f.invert(&a)), u.modpow(&(&p - 2u8), &p));
            prop_assert_eq!(
                value(r, &f.pow_p58(&a)),
                u.modpow(&((&p - 5u8) >> 3usize), &p)
            );
            let (choice, root) = f.sqrt_ratio_i(&a, &b);
            let (want_choice, want_root) = reference_sqrt_ratio_i(&u, &v);
            prop_assert_eq!(choice, want_choice);
            prop_assert_eq!(value(r, &root), want_root);
        }
    }

    #[test]
    fn prop_batch_invert_matches_bigint_with_zeros(
        seeds in prop::collection::vec(
            (any::<bool>(), prop::collection::vec((any::<u8>(), any::<u64>()), 10)),
            1..6,
        ),
    ) {
        for r in RADICES {
            let f = Field(r);
            // Zero elements (which must stay zero) are mixed in at random.
            let elems: Vec<EvalValue> = seeds
                .iter()
                .map(|(is_zero, s)| if *is_zero { f.small(0) } else { limbs(r, s) })
                .collect();
            let p = p();
            for (input, output) in elems.iter().zip(f.batch_invert(&elems)) {
                let x = value(r, input);
                prop_assert_eq!(value(r, &output), x.modpow(&(&p - 2u8), &p));
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Compiled code (i128) agrees with the evaluator on the new operations
// ---------------------------------------------------------------------------

const NATIVE_DRIVER: &str = r#"
fn upstream_native_driver() -> (Array<Int, 32>, Array<Int, 32>, Array<Int, 32>, Int, Int, Int) {
  let r: unique Array<Int, 5> = radix_x86_64_u64();
  let bytes: unique Array<Int, 32> = [
    4, 254, 223, 152, 167, 250, 10, 104, 132, 146, 189, 89, 8, 7, 167, 3,
    158, 209, 246, 242, 225, 217, 226, 164, 164, 81, 71, 54, 243, 195, 169, 23
  ];
  let a: unique Array<Int, 5> = fe25519_from_bytes(r, bytes);
  let mut pair: unique Array<Int, 10> = Array::fill(10, 0);
  let sq2: unique Array<Int, 5> = fe25519_sq2(r, a);
  for j in 0..5 {
    pair = pair.set_inplace(j, a[j]);
  }
  let inv: unique Array<Int, 10> = fe25519_batch_invert(r, pair, 2);
  let mut first: unique Array<Int, 5> = Array::fill(5, 0);
  for j in 0..5 {
    first = first.set_inplace(j, inv[j]);
  }
  let res: (Int, unique Array<Int, 5>) = fe25519_sqrt_ratio_i(r, a, sq2);
  let negated: unique Array<Int, 5> = fe25519_conditional_negate(r, a, 1);
  return (
    fe25519_as_bytes(r, first),
    fe25519_as_bytes(r, res.1),
    fe25519_as_bytes(r, fe25519_pow_p58(r, a)),
    res.0,
    fe25519_ct_eq(r, a, negated),
    fe25519_is_negative(r, a)
  );
}
"#;

#[test]
fn compiled_new_operations_match_evaluator() {
    let src = format!("{}\n{NATIVE_DRIVER}", example_source());
    let table = checked_fns(&src);
    let expected =
        eval_zero_arg_in_program(&table["upstream_native_driver"], &table).expect("eval driver");

    // The evaluator result itself is pinned to the upstream constants.
    let EvalValue::Tuple(parts) = &expected else {
        panic!("expected tuple");
    };
    assert_eq!(parts[0], array(AINV_BYTES.iter().map(|&x| i128::from(x))));
    assert_eq!(parts[2], array(AP58_BYTES.iter().map(|&x| i128::from(x))));

    let opts = RustCodegenOptions {
        int_width: IntWidth::I128,
        fold_comptime: true,
        emit_forbid_unsafe: true,
        overflow: OverflowMode::Trap,
        extern_linkage: Default::default(),
    };
    let emitted =
        emit_rust_binary_source(&src, "println!(\"{:?}\", upstream_native_driver());", &opts)
            .expect("emit");
    let dir = std::env::temp_dir().join(format!("qme_upstream_fe25519_{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let rs = dir.join("driver.rs");
    let bin = dir.join("driver");
    std::fs::write(&rs, &emitted.rust_source).expect("write source");
    let status = Command::new("rustc")
        .args(["--edition", "2021", "-C", "opt-level=2", "-o"])
        .arg(&bin)
        .arg(&rs)
        .status()
        .expect("spawn rustc");
    assert!(status.success(), "rustc failed on emitted source");
    let out = Command::new(&bin).output().expect("run driver");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let printed = String::from_utf8(out.stdout).expect("utf8");

    let digits = |s: &str| -> Vec<String> {
        s.split(|c: char| !c.is_ascii_digit())
            .filter(|t| !t.is_empty())
            .map(str::to_owned)
            .collect()
    };
    assert_eq!(digits(&printed), digits(&expected.to_string()), "{printed}");
    let _ = std::fs::remove_dir_all(&dir);
}
