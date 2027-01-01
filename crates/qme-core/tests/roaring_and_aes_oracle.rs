//! Differential Oracles & Constant-Time Audits for:
//!   1. `examples/aes256_consttime.qme` — NIST FIPS-197 Appendix C.3 + all-256 S-box + 4-block bitsliced fuzzing
//!   2. `examples/roaring_bitmap.qme`   — All 3x3 cross-container ops, structural invariants, & dynamic `runOptimize`

use proptest::prelude::*;
use qme_core::lang::{
    build_fn_tables, check_source, eval_fn_call_in_program, eval_zero_arg_in_program,
    parse_program, Block, EvalValue, Expr, FnDecl, Item, Stmt,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;

fn load_example(filename: &str) -> (String, BTreeMap<String, FnDecl>, BTreeMap<String, FnDecl>) {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
        .join(filename);
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {filename}: {e}"));
    let prog = parse_program(&src).unwrap_or_else(|e| panic!("parse {filename}: {e}"));
    let report = check_source(&src);
    assert!(
        report.is_ok(),
        "{filename} failed static check: {:?}",
        report.diagnostics
    );
    let (orig, erased) = build_fn_tables(&prog);
    (src, orig, erased)
}

fn eval_both(
    orig: &BTreeMap<String, FnDecl>,
    erased: &BTreeMap<String, FnDecl>,
    fn_name: &str,
    args: Vec<EvalValue>,
) -> EvalValue {
    let v_orig = eval_fn_call_in_program(fn_name, args.clone(), orig)
        .unwrap_or_else(|e| panic!("eval orig {fn_name}: {e}"));
    let v_erased = eval_fn_call_in_program(fn_name, args, erased)
        .unwrap_or_else(|e| panic!("eval erased {fn_name}: {e}"));
    assert_eq!(
        v_orig, v_erased,
        "Grade-0 erasure changed semantics of {fn_name}"
    );
    v_orig
}

fn to_qme_bytes(bytes: &[u8]) -> EvalValue {
    EvalValue::Array(bytes.iter().map(|&b| EvalValue::Int(i128::from(b))).collect())
}

fn to_qme_ints(xs: &[i128]) -> EvalValue {
    EvalValue::Array(xs.iter().copied().map(EvalValue::Int).collect())
}

fn expect_bytes(val: EvalValue) -> Vec<u8> {
    match val {
        EvalValue::Array(elems) => elems
            .into_iter()
            .map(|e| match e {
                EvalValue::Int(n) if (0..=255).contains(&n) => n as u8,
                other => panic!("expected byte 0..=255, got {other}"),
            })
            .collect(),
        other => panic!("expected Array, got {other}"),
    }
}

fn expect_ints(val: EvalValue) -> Vec<i128> {
    match val {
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

// ============================================================================
// 1. Independent Rust FIPS-197 AES-256 Reference Oracle (Standard S-Box Table)
// ============================================================================

#[rustfmt::skip]
const FIPS197_SBOX: [u8; 256] = [
    0x63,0x7c,0x77,0x7b,0xf2,0x6b,0x6f,0xc5,0x30,0x01,0x67,0x2b,0xfe,0xd7,0xab,0x76,
    0xca,0x82,0xc9,0x7d,0xfa,0x59,0x47,0xf0,0xad,0xd4,0xa2,0xaf,0x9c,0xa4,0x72,0xc0,
    0xb7,0xfd,0x93,0x26,0x36,0x3f,0xf7,0xcc,0x34,0xa5,0xe5,0xf1,0x71,0xd8,0x31,0x15,
    0x04,0xc7,0x23,0xc3,0x18,0x96,0x05,0x9a,0x07,0x12,0x80,0xe2,0xeb,0x27,0xb2,0x75,
    0x09,0x83,0x2c,0x1a,0x1b,0x6e,0x5a,0xa0,0x52,0x3b,0xd6,0xb3,0x29,0xe3,0x2f,0x84,
    0x53,0xd1,0x00,0xed,0x20,0xfc,0xb1,0x5b,0x6a,0xcb,0xbe,0x39,0x4a,0x4c,0x58,0xcf,
    0xd0,0xef,0xaa,0xfb,0x43,0x4d,0x33,0x85,0x45,0xf9,0x02,0x7f,0x50,0x3c,0x9f,0xa8,
    0x51,0xa3,0x40,0x8f,0x92,0x9d,0x38,0xf5,0xbc,0xb6,0xda,0x21,0x10,0xff,0xf3,0xd2,
    0xcd,0x0c,0x13,0xec,0x5f,0x97,0x44,0x17,0xc4,0xa7,0x7e,0x3d,0x64,0x5d,0x19,0x73,
    0x60,0x81,0x4f,0xdc,0x22,0x2a,0x90,0x88,0x46,0xee,0xb8,0x14,0xde,0x5e,0x0b,0xdb,
    0xe0,0x32,0x3a,0x0a,0x49,0x06,0x24,0x5c,0xc2,0xd3,0xac,0x62,0x91,0x95,0xe4,0x79,
    0xe7,0xc8,0x37,0x6d,0x8d,0xd5,0x4e,0xa9,0x6c,0x56,0xf4,0xea,0x65,0x7a,0xae,0x08,
    0xba,0x78,0x25,0x2e,0x1c,0xa6,0xb4,0xc6,0xe8,0xdd,0x74,0x1f,0x4b,0xbd,0x8b,0x8a,
    0x70,0x3e,0xb5,0x66,0x48,0x03,0xf6,0x0e,0x61,0x35,0x57,0xb9,0x86,0xc1,0x1d,0x9e,
    0xe1,0xf8,0x98,0x11,0x69,0xd9,0x8e,0x94,0x9b,0x1e,0x87,0xe9,0xce,0x55,0x28,0xdf,
    0x8c,0xa1,0x89,0x0d,0xbf,0xe6,0x42,0x68,0x41,0x99,0x2d,0x0f,0xb0,0x54,0xbb,0x16,
];

fn rust_xtime(x: u8) -> u8 {
    (x << 1) ^ if (x & 0x80) != 0 { 0x1b } else { 0 }
}

fn rust_aes256_expand_key(key: &[u8; 32]) -> [u8; 240] {
    let mut rk = [0u8; 240];
    rk[..32].copy_from_slice(key);
    let mut rcon = 1u8;
    for w in 8..60 {
        let off = w * 4;
        let mut t = [rk[off - 4], rk[off - 3], rk[off - 2], rk[off - 1]];
        if w % 8 == 0 {
            t = [
                FIPS197_SBOX[t[1] as usize] ^ rcon,
                FIPS197_SBOX[t[2] as usize],
                FIPS197_SBOX[t[3] as usize],
                FIPS197_SBOX[t[0] as usize],
            ];
            rcon = rust_xtime(rcon);
        } else if w % 8 == 4 {
            for byte in &mut t {
                *byte = FIPS197_SBOX[*byte as usize];
            }
        }
        for i in 0..4 {
            rk[off + i] = rk[off - 32 + i] ^ t[i];
        }
    }
    rk
}

fn rust_aes256_encrypt_block(key: &[u8; 32], pt: &[u8; 16]) -> [u8; 16] {
    let rk = rust_aes256_expand_key(key);
    let mut s = [0u8; 16];
    for i in 0..16 {
        s[i] = pt[i] ^ rk[i];
    }
    for round in 1..=14 {
        for byte in &mut s {
            *byte = FIPS197_SBOX[*byte as usize];
        }
        // ShiftRows
        let sh = [
            s[0], s[5], s[10], s[15], s[4], s[9], s[14], s[3], s[8], s[13], s[2], s[7], s[12],
            s[1], s[6], s[11],
        ];
        s = sh;
        if round < 14 {
            let mut mc = [0u8; 16];
            for c in 0..4 {
                let (a0, a1, a2, a3) = (s[4 * c], s[4 * c + 1], s[4 * c + 2], s[4 * c + 3]);
                let t = a0 ^ a1 ^ a2 ^ a3;
                mc[4 * c] = a0 ^ t ^ rust_xtime(a0 ^ a1);
                mc[4 * c + 1] = a1 ^ t ^ rust_xtime(a1 ^ a2);
                mc[4 * c + 2] = a2 ^ t ^ rust_xtime(a2 ^ a3);
                mc[4 * c + 3] = a3 ^ t ^ rust_xtime(a3 ^ a0);
            }
            s = mc;
        }
        for i in 0..16 {
            s[i] ^= rk[round * 16 + i];
        }
    }
    s
}

/// Counts `Stmt::If` nodes inside a `.qme` block (used for static constant-time branch auditing).
fn count_if_stmts(block: &Block) -> usize {
    let mut count = 0;
    for stmt in &block.stmts {
        match stmt {
            Stmt::If {
                then_block,
                else_block,
                ..
            } => {
                count += 1 + count_if_stmts(then_block);
                if let Some(eb) = else_block {
                    count += count_if_stmts(eb);
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } => {
                count += count_if_stmts(body);
            }
            _ => {}
        }
    }
    if let Some(tail) = &block.tail_expr {
        count += count_if_in_expr(tail);
    }
    count
}

fn count_if_in_expr(expr: &Expr) -> usize {
    match expr {
        Expr::Block(b) | Expr::Region { body: b, .. } => count_if_stmts(b),
        _ => 0,
    }
}

#[test]
fn aes256_nist_fips197_appendix_c3_and_all_256_sbox_exact() {
    let (_src, orig, erased) = load_example("aes256_consttime.qme");

    // 1. Official zero-arg demo
    let demo_orig = eval_zero_arg_in_program(&orig["demo_aes256_nist_fips197"], &orig)
        .expect("eval AES-256 demo");
    let demo_erased = eval_zero_arg_in_program(&erased["demo_aes256_nist_fips197"], &erased)
        .expect("eval erased AES-256 demo");
    assert_eq!(demo_orig, demo_erased);
    assert_eq!(
        demo_orig,
        EvalValue::Tuple(vec![EvalValue::Bool(true), EvalValue::Bool(true)])
    );

    // 2. Official NIST FIPS-197 Appendix C.3 AES-256 test vector
    let key: [u8; 32] = core::array::from_fn(|i| i as u8);
    let pt: [u8; 16] = core::array::from_fn(|i| (i as u8) * 0x11);
    let expected_ct: [u8; 16] = [
        0x8e, 0xa2, 0xb7, 0xca, 0x51, 0x67, 0x45, 0xbf, 0xea, 0xfc, 0x49, 0x90, 0x4b, 0x49, 0x60,
        0x89,
    ];
    assert_eq!(rust_aes256_encrypt_block(&key, &pt), expected_ct);

    let got_bs1 = expect_bytes(eval_both(
        &orig,
        &erased,
        "aes256_encrypt_bitsliced_ct",
        vec![to_qme_bytes(&key), to_qme_bytes(&pt), EvalValue::Int(1)],
    ));
    assert_eq!(
        got_bs1.as_slice(),
        expected_ct.as_slice(),
        "1-block bitsliced AES-256 must match NIST FIPS-197 Appendix C.3 exactly"
    );

    // 3. Exhaustive all-256-byte check of BOTH algebraic AND bitsliced constant-time S-box!
    //    Pack 64 bytes at a time into 4 parallel 16-byte blocks (full u64 bitslice width!)
    for chunk in 0..4usize {
        let mut input64 = [0u8; 64];
        for (i, slot) in input64.iter_mut().enumerate() {
            *slot = (chunk * 64 + i) as u8;
        }
        let planes = eval_both(
            &orig,
            &erased,
            "bitslice_pack",
            vec![to_qme_bytes(&input64), EvalValue::Int(4)],
        );
        let all_ones = (1i128 << 64) - 1;
        let sb_planes = eval_both(
            &orig,
            &erased,
            "sub_bytes_bs",
            vec![planes, EvalValue::Int(all_ones)],
        );
        let got64 = expect_bytes(eval_both(
            &orig,
            &erased,
            "bitslice_unpack",
            vec![sb_planes, EvalValue::Int(4)],
        ));
        for (i, &got_byte) in got64.iter().enumerate().take(64) {
            let x = (chunk * 64 + i) as u8;
            let expected = FIPS197_SBOX[x as usize];
            assert_eq!(
                got_byte, expected,
                "bitsliced S-box mismatch at byte 0x{x:02x}"
            );
            let alg = match eval_both(&orig, &erased, "sbox_algebraic_ct", vec![EvalValue::Int(i128::from(x))]) {
                EvalValue::Int(v) => v as u8,
                other => panic!("expected Int, got {other}"),
            };
            assert_eq!(
                alg, expected,
                "algebraic constant-time S-box mismatch at byte 0x{x:02x}"
            );
        }
    }
}

#[test]
fn aes256_static_constant_time_branch_and_table_audit() {
    let (src, _orig, _erased) = load_example("aes256_consttime.qme");
    let prog = parse_program(&src).expect("parse aes256_consttime.qme");

    // Zero branch statements allowed in ANY core constant-time cipher primitive!
    let branch_free_fns = [
        "gf256_mul_ct",
        "gf256_inv_ct",
        "sbox_algebraic_ct",
        "xtime_ct",
        "gf256_sq_bs",
        "gf256_mul_bs",
        "sub_bytes_bs",
        "shift_rows_plane",
        "shift_rows_bs",
        "rot_col1_plane",
        "rot_col2_plane",
        "mix_columns_bs",
        "xor_planes",
    ];
    for item in &prog.items {
        if let Item::Fn(f) = item
            && branch_free_fns.contains(&f.name.as_str())
        {
            let ifs = count_if_stmts(&f.body);
            assert_eq!(
                ifs, 0,
                "Constant-time primitive `{}` must contain ZERO `if` branches (found {})",
                f.name, ifs
            );
        }
    }
    // No 256-entry S-box table anywhere in source
    assert!(
        !src.contains("Array::fill(256"),
        "constant-time AES-256 must NOT allocate a 256-entry S-box lookup table"
    );
}

// ============================================================================
// 2. Independent Rust BTreeSet Oracle & Container Invariant Checker for Roaring
// ============================================================================

const CHUNK_SIZE: usize = 256;
const MAX_ARRAY: usize = 32;

fn encode_array(set: &BTreeSet<u16>) -> Vec<i128> {
    let mut v = vec![0i128, set.len() as i128];
    for &x in set {
        v.push(i128::from(x));
    }
    v
}

fn encode_bitmap(set: &BTreeSet<u16>) -> Vec<i128> {
    let mut words = [0u64; 4];
    for &x in set {
        words[(x / 64) as usize] |= 1u64 << (x % 64);
    }
    vec![
        1,
        set.len() as i128,
        i128::from(words[0]),
        i128::from(words[1]),
        i128::from(words[2]),
        i128::from(words[3]),
    ]
}

fn encode_runs(set: &BTreeSet<u16>) -> Vec<i128> {
    let mut runs: Vec<(u16, u16)> = Vec::new();
    for &x in set {
        if let Some(last) = runs.last_mut()
            && last.0 + last.1 + 1 == x
        {
            last.1 += 1;
            continue;
        }
        runs.push((x, 0));
    }
    let mut v = vec![2i128, runs.len() as i128];
    for (s, l) in runs {
        v.push(i128::from(s));
        v.push(i128::from(l));
    }
    v
}

/// Decodes a `.qme` Roaring container AND rigorously checks ALL structural invariants!
fn decode_and_verify_roaring_invariants(raw: &[i128]) -> BTreeSet<u16> {
    assert!(raw.len() >= 2, "container too short: {raw:?}");
    let mut set = BTreeSet::new();
    match raw[0] {
        0 => {
            // ArrayContainer: strictly sorted unique elements in 0..256, len <= MAX_ARRAY
            let len = raw[1] as usize;
            assert_eq!(raw.len(), 2 + len, "ArrayContainer length mismatch");
            assert!(
                len <= MAX_ARRAY,
                "ArrayContainer exceeded MAX_ARRAY ({len} > {MAX_ARRAY})"
            );
            let mut prev: Option<u16> = None;
            for &val in &raw[2..] {
                assert!((0..CHUNK_SIZE as i128).contains(&val), "OOB element {val}");
                let u = val as u16;
                if let Some(p) = prev {
                    assert!(u > p, "ArrayContainer not strictly sorted: {p} >= {u}");
                }
                prev = Some(u);
                set.insert(u);
            }
        }
        1 => {
            // BitmapContainer: exact cached cardinality, card > MAX_ARRAY
            assert_eq!(raw.len(), 6, "BitmapContainer must have 6 slots");
            let cached_card = raw[1] as usize;
            for (w_idx, &word_i) in raw[2..6].iter().enumerate() {
                assert!(word_i >= 0 && word_i <= i128::from(u64::MAX));
                let w = word_i as u64;
                for bit in 0..64 {
                    if ((w >> bit) & 1) == 1 {
                        set.insert((w_idx * 64 + bit) as u16);
                    }
                }
            }
            assert_eq!(
                set.len(),
                cached_card,
                "BitmapContainer cached cardinality mismatch"
            );
            assert!(
                cached_card > MAX_ARRAY,
                "BitmapContainer should have demoted to Array (card={cached_card} <= {MAX_ARRAY})"
            );
        }
        2 => {
            // RunContainer: strictly disjoint intervals (note: and_run_run preserves disjointness)
            let n_runs = raw[1] as usize;
            assert_eq!(raw.len(), 2 + 2 * n_runs, "RunContainer length mismatch");
            let mut prev_end: Option<u16> = None;
            for r in 0..n_runs {
                let s = raw[2 + 2 * r];
                let l = raw[2 + 2 * r + 1];
                assert!(s >= 0 && l >= 0 && s + l < CHUNK_SIZE as i128);
                let (su, lu) = (s as u16, l as u16);
                if let Some(pe) = prev_end {
                    assert!(su > pe, "RunContainer overlapping/unsorted runs: {pe} vs {su}");
                }
                for x in su..=su + lu {
                    set.insert(x);
                }
                prev_end = Some(su + lu);
            }
        }
        other => panic!("unknown Roaring container kind {other}"),
    }
    set
}

/// Lifts the oracle's flat `[kind, len, payload...]` form into the `.qme` `Container` enum.
fn to_container(flat: &[i128]) -> EvalValue {
    let variant = match flat[0] {
        0 => "ArrayC",
        1 => "BitmapC",
        2 => "RunC",
        other => panic!("unknown kind {other}"),
    };
    EvalValue::Enum {
        enum_name: "Container".to_string(),
        variant: variant.to_string(),
        fields: vec![EvalValue::Int(flat[1]), to_qme_ints(&flat[2..])],
    }
}

/// Flattens a `.qme` `Container` back to `[kind, len, payload...]` without dropping or
/// repairing anything, so the invariant checker still sees the real payload length.
fn from_container(val: EvalValue) -> Vec<i128> {
    let EvalValue::Enum {
        enum_name,
        variant,
        fields,
    } = val
    else {
        panic!("expected Container, got {val}");
    };
    assert_eq!(enum_name, "Container");
    let kind = match variant.as_str() {
        "ArrayC" => 0,
        "BitmapC" => 1,
        "RunC" => 2,
        other => panic!("unknown Container variant {other}"),
    };
    let [EvalValue::Int(len), payload]: [EvalValue; 2] =
        fields.try_into().expect("Container variant has 2 fields")
    else {
        panic!("Container length field must be Int");
    };
    let mut flat = vec![kind, len];
    flat.extend(expect_ints(payload));
    flat
}

fn container_byte_cost(raw: &[i128]) -> usize {
    match raw[0] {
        0 => 2 * (raw[1] as usize),
        1 => 4 * 8,
        2 => 4 * (raw[1] as usize),
        other => panic!("unknown kind {other}"),
    }
}

#[test]
fn roaring_bitmap_demo_and_all_9_container_pairs_smoke() {
    let (_src, orig, erased) = load_example("roaring_bitmap.qme");
    let demo_orig = eval_zero_arg_in_program(&orig["demo_roaring_containers"], &orig)
        .expect("eval roaring demo");
    let demo_erased = eval_zero_arg_in_program(&erased["demo_roaring_containers"], &erased)
        .expect("eval erased roaring demo");
    assert_eq!(demo_orig, demo_erased);
    assert_eq!(
        demo_orig,
        EvalValue::Tuple(vec![
            EvalValue::Bool(true),
            EvalValue::Bool(true),
            EvalValue::Bool(true)
        ])
    );

    // Explicitly hit ALL 3x3 = 9 cross-container pairs (Array|Bitmap|Run) x (Array|Bitmap|Run)!
    let set_sparse: BTreeSet<u16> = [1, 5, 10, 11, 12, 63, 64, 128, 255].into_iter().collect();
    let set_dense: BTreeSet<u16> = (0..256u16).filter(|x| x % 3 != 0).collect(); // 170 elems -> Bitmap
    let set_runs: BTreeSet<u16> = (10..=80).chain(120..=200).collect(); // 2 runs -> Run

    let reps_a = [
        ("Array", &set_sparse, encode_array(&set_sparse)),
        ("Bitmap", &set_dense, encode_bitmap(&set_dense)),
        ("Run", &set_runs, encode_runs(&set_runs)),
    ];
    let reps_b = [
        ("Array", &set_sparse, encode_array(&set_sparse)),
        ("Bitmap", &set_dense, encode_bitmap(&set_dense)),
        ("Run", &set_runs, encode_runs(&set_runs)),
    ];

    for (na, sa, ca) in &reps_a {
        for (nb, sb, cb) in &reps_b {
            let expected_and: BTreeSet<u16> = sa.intersection(sb).copied().collect();
            let expected_or: BTreeSet<u16> = sa.union(sb).copied().collect();

            let raw_and = from_container(eval_both(
                &orig,
                &erased,
                "roaring_and",
                vec![to_container(ca), to_container(cb)],
            ));
            let got_and = decode_and_verify_roaring_invariants(&raw_and);
            assert_eq!(got_and, expected_and, "AND mismatch for ({na}, {nb})");

            let raw_or = from_container(eval_both(
                &orig,
                &erased,
                "roaring_or",
                vec![to_container(ca), to_container(cb)],
            ));
            let got_or = decode_and_verify_roaring_invariants(&raw_or);
            assert_eq!(got_or, expected_or, "OR mismatch for ({na}, {nb})");
        }
    }
}

// ============================================================================
// 3. Differential `proptest` Fuzzing: 4-Block AES-256 & Adaptive Roaring Bitmaps
// ============================================================================

fn roaring_set_strategy() -> impl Strategy<Value = BTreeSet<u16>> {
    // Mix sparse sets (Array), dense sets (Bitmap), and contiguous ranges (Run)
    prop_oneof![
        // Sparse sets (0..25 elements)
        prop::collection::btree_set(0u16..256, 0..=25),
        // Dense sets (35..200 elements)
        prop::collection::btree_set(0u16..256, 35..=200),
        // Contiguous run clusters (1..4 intervals)
        prop::collection::vec((0u16..240, 0u16..50), 1..=4).prop_map(|ranges| {
            let mut s = BTreeSet::new();
            for (start, len) in ranges {
                let end = (start + len).min(255);
                for x in start..=end {
                    s.insert(x);
                }
            }
            s
        }),
    ]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(16))]

    /// Fuzzes 4-block parallel constant-time bitsliced AES-256 (full 64-bit word lane width!)
    /// against an independent Rust FIPS-197 table-driven oracle + Grade-0 erasure equivalence.
    #[test]
    fn prop_aes256_bitsliced_4blocks_matches_fips197_oracle(
        key in prop::array::uniform32(any::<u8>()),
        pt_blocks in prop::collection::vec(prop::array::uniform16(any::<u8>()), 4..=4),
    ) {
        let (_src, orig, erased) = load_example("aes256_consttime.qme");

        let mut pt_flat = Vec::with_capacity(64);
        let mut expected_flat = Vec::with_capacity(64);
        for blk in &pt_blocks {
            pt_flat.extend_from_slice(blk);
            expected_flat.extend_from_slice(&rust_aes256_encrypt_block(&key, blk));
        }

        let got = expect_bytes(eval_both(
            &orig,
            &erased,
            "aes256_encrypt_bitsliced_ct",
            vec![to_qme_bytes(&key), to_qme_bytes(&pt_flat), EvalValue::Int(4)],
        ));
        prop_assert_eq!(got, expected_flat);
    }

    /// Fuzzes Roaring Bitmaps across arbitrary sets & container kinds:
    /// checks `roaring_and`, `roaring_or`, `roaring_contains`, and optimal `roaring_run_optimize`.
    #[test]
    fn prop_roaring_bitmap_all_ops_and_dynamic_run_optimize_match_btreeset(
        sa in roaring_set_strategy(),
        sb in roaring_set_strategy(),
        kind_a in 0u8..3,
        kind_b in 0u8..3,
        probes in prop::collection::vec(0u16..256, 6..=6),
    ) {
        let (_src, orig, erased) = load_example("roaring_bitmap.qme");

        let encode_with_pref = |s: &BTreeSet<u16>, pref: u8| -> Vec<i128> {
            match pref {
                0 if s.len() <= MAX_ARRAY => encode_array(s),
                1 if s.len() > MAX_ARRAY => encode_bitmap(s),
                2 => encode_runs(s),
                _ => {
                    if s.len() <= MAX_ARRAY {
                        encode_array(s)
                    } else {
                        encode_bitmap(s)
                    }
                }
            }
        };

        let ca = encode_with_pref(&sa, kind_a);
        let cb = encode_with_pref(&sb, kind_b);

        // 1. Membership queries match BTreeSet::contains
        for &p in &probes {
            let got_in = eval_both(
                &orig,
                &erased,
                "roaring_contains",
                vec![to_container(&ca), EvalValue::Int(i128::from(p))],
            );
            prop_assert_eq!(got_in, EvalValue::Bool(sa.contains(&p)));
        }

        // 2. Intersection matches BTreeSet::intersection & satisfies strict invariants
        let expected_and: BTreeSet<u16> = sa.intersection(&sb).copied().collect();
        let raw_and = from_container(eval_both(
            &orig,
            &erased,
            "roaring_and",
            vec![to_container(&ca), to_container(&cb)],
        ));
        prop_assert_eq!(decode_and_verify_roaring_invariants(&raw_and), expected_and);

        // 3. Union matches BTreeSet::union & dynamically promotes Array -> Bitmap when > 32
        let expected_or: BTreeSet<u16> = sa.union(&sb).copied().collect();
        let raw_or = from_container(eval_both(
            &orig,
            &erased,
            "roaring_or",
            vec![to_container(&ca), to_container(&cb)],
        ));
        prop_assert_eq!(decode_and_verify_roaring_invariants(&raw_or), expected_or);

        // 4. `roaring_run_optimize` preserves set semantics AND picks minimum-byte representation!
        let raw_opt = from_container(eval_both(
            &orig,
            &erased,
            "roaring_run_optimize",
            vec![to_container(&ca)],
        ));
        prop_assert_eq!(decode_and_verify_roaring_invariants(&raw_opt), sa.clone());
        let opt_cost = container_byte_cost(&raw_opt);
        let run_cost = container_byte_cost(&encode_runs(&sa));
        let non_run_cost = if sa.len() <= MAX_ARRAY {
            2 * sa.len()
        } else {
            32
        };
        prop_assert!(
            opt_cost <= run_cost.min(non_run_cost),
            "run_optimize failed minimality: got {} bytes vs min({}, {})",
            opt_cost,
            run_cost,
            non_run_cost
        );
    }
}
