//! Upstream AES-256 test suites run against `examples/aes256_consttime.qme`.
//!
//! Origins and licences (details in `tests/upstream/aes256/README.md`):
//!   * NIST FIPS-197 Appendix C.3 and the AESAVS ECB sets GFSbox / KeySbox / VarKey / VarTxt /
//!     MMT for 256-bit keys (public domain), mirrored by `pyca/cryptography`.
//!   * RustCrypto `block-ciphers`, `aes` 0.9.4 (MIT OR Apache-2.0): `tests/mod.rs` with its NESSIE
//!     `tests/data/aes256.blb`, and the round-function vectors of `tests/hazmat.rs`.
//!   * `aes::Aes256` is the differential oracle.
//!
//! Every expected value is asserted against the output of the QME implementation under the
//! evaluator. Vectors sharing a key are batched into one call of up to 4 parallel blocks.

use aes::Aes256;
use aes::cipher::{BlockCipherDecrypt, BlockCipherEncrypt, KeyInit};
use proptest::prelude::*;
use qme_core::lang::{
    Block, EvalValue, Expr, FnDecl, Item, Stmt, build_fn_tables, check_source,
    eval_fn_call_in_program, parse_program,
};
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

const ENCRYPT: &str = "aes256_encrypt_bitsliced_ct";
const DECRYPT: &str = "aes256_decrypt_bitsliced_ct";
const LANES: usize = 4;

type Fns = BTreeMap<String, FnDecl>;

fn example_source() -> String {
    let path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/aes256_consttime.qme");
    fs::read_to_string(path).expect("read aes256_consttime.qme")
}

fn load_fns() -> Fns {
    let src = example_source();
    let report = check_source(&src);
    assert!(report.is_ok(), "static check: {:?}", report.diagnostics);
    build_fn_tables(&parse_program(&src).expect("parse")).0
}

fn call(fns: &Fns, name: &str, args: Vec<EvalValue>) -> EvalValue {
    eval_fn_call_in_program(name, args, fns).unwrap_or_else(|e| panic!("eval {name}: {e}"))
}

fn qbytes(bytes: &[u8]) -> EvalValue {
    EvalValue::Array(
        bytes
            .iter()
            .map(|&b| EvalValue::Int(i128::from(b)))
            .collect(),
    )
}

fn qint(n: usize) -> EvalValue {
    EvalValue::Int(n as i128)
}

fn bytes_of(val: EvalValue) -> Vec<u8> {
    let EvalValue::Array(elems) = val else {
        panic!("expected Array, got {val}");
    };
    elems
        .into_iter()
        .map(|e| match e {
            EvalValue::Int(n) => u8::try_from(n).expect("byte out of range"),
            other => panic!("expected byte, got {other}"),
        })
        .collect()
}

fn cipher(fns: &Fns, op: &str, key: &[u8], data: &[u8]) -> Vec<u8> {
    assert_eq!(data.len() % 16, 0);
    let mut out = Vec::with_capacity(data.len());
    for chunk in data.chunks(16 * LANES) {
        out.extend(bytes_of(call(
            fns,
            op,
            vec![qbytes(key), qbytes(chunk), qint(chunk.len() / 16)],
        )));
    }
    out
}

fn unhex(s: &str) -> Vec<u8> {
    assert_eq!(s.len() % 2, 0, "odd hex: {s}");
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex"))
        .collect()
}

fn hex16(s: &str) -> [u8; 16] {
    unhex(s).try_into().expect("16 bytes")
}

// ---------------------------------------------------------------------------
// Vector loading
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct Vector {
    key: Vec<u8>,
    pt: Vec<u8>,
    ct: Vec<u8>,
}

fn vector_file(name: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/upstream/aes256")
        .join(name);
    fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {name}: {e}"))
}

/// Parses an AESAVS `.rsp` file into its `[ENCRYPT]` and `[DECRYPT]` sections.
fn rsp(name: &str, per_direction: usize) -> (Vec<Vector>, Vec<Vector>) {
    let (mut enc, mut dec) = (Vec::new(), Vec::new());
    let mut decrypting = None;
    let mut fields: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    for line in vector_file(name).lines().map(str::trim) {
        match line {
            "[ENCRYPT]" => decrypting = Some(false),
            "[DECRYPT]" => decrypting = Some(true),
            _ => {
                if let Some((k, v)) = line.split_once(" = ")
                    && k != "COUNT"
                {
                    fields.insert(k.to_string(), unhex(v));
                }
                if fields.len() == 3 {
                    let mut take = |k: &str| fields.remove(k).expect("field");
                    let v = Vector {
                        key: take("KEY"),
                        pt: take("PLAINTEXT"),
                        ct: take("CIPHERTEXT"),
                    };
                    assert_eq!(v.key.len(), 32);
                    assert_eq!(v.pt.len(), v.ct.len());
                    if decrypting.expect("section header") {
                        dec.push(v);
                    } else {
                        enc.push(v);
                    }
                }
            }
        }
    }
    assert!(fields.is_empty(), "{name}: truncated vector");
    assert_eq!(enc.len(), per_direction, "{name} encrypt count");
    assert_eq!(dec.len(), per_direction, "{name} decrypt count");
    (enc, dec)
}

fn nessie() -> Vec<Vector> {
    let out: Vec<Vector> = vector_file("nessie_aes256.txt")
        .lines()
        .filter(|l| !l.starts_with('#'))
        .map(|l| {
            let f: Vec<&str> = l.split_whitespace().collect();
            assert_eq!(f.len(), 3);
            Vector {
                key: unhex(f[0]),
                pt: unhex(f[1]),
                ct: unhex(f[2]),
            }
        })
        .collect();
    assert_eq!(out.len(), 1284, "NESSIE vector count");
    out
}

const NIST_SETS: [(&str, usize); 5] = [
    ("ECBGFSbox256.rsp", 5),
    ("ECBKeySbox256.rsp", 16),
    ("ECBVarKey256.rsp", 256),
    ("ECBVarTxt256.rsp", 128),
    ("ECBMMT256.rsp", 10),
];

/// Runs every vector in one direction. Single-block vectors with a common key share lanes;
/// multi-block messages are chunked. Work is spread over the available cores.
fn check_vectors(label: &str, vectors: &[Vector], op: &str) {
    let fns = load_fns();
    let decrypt = op == DECRYPT;
    let mut by_key: BTreeMap<&[u8], Vec<&Vector>> = BTreeMap::new();
    for v in vectors {
        by_key.entry(&v.key).or_default().push(v);
    }
    // (key, input, expected output)
    let mut jobs: Vec<(&[u8], Vec<u8>, Vec<u8>)> = Vec::new();
    for (key, group) in &by_key {
        let (mut input, mut want) = (Vec::new(), Vec::new());
        for v in group {
            let (from, to) = if decrypt {
                (&v.ct, &v.pt)
            } else {
                (&v.pt, &v.ct)
            };
            input.extend_from_slice(from);
            want.extend_from_slice(to);
        }
        for (i, w) in input.chunks(16 * LANES).zip(want.chunks(16 * LANES)) {
            jobs.push((key, i.to_vec(), w.to_vec()));
        }
    }
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    let per_thread = jobs.len().div_ceil(threads).max(1);
    std::thread::scope(|scope| {
        for part in jobs.chunks(per_thread) {
            let fns = &fns;
            scope.spawn(move || {
                for (key, input, want) in part {
                    let got = cipher(fns, op, key, input);
                    assert_eq!(&got, want, "{label} {op} key={key:02x?} in={input:02x?}");
                }
            });
        }
    });
    println!("{label}: {} vectors passed through {op}", vectors.len());
}

// ---------------------------------------------------------------------------
// NIST FIPS-197 and AESAVS
// ---------------------------------------------------------------------------

#[test]
fn fips197_appendix_c3_encrypt_and_decrypt() {
    let src = example_source();
    let (orig, erased) = build_fn_tables(&parse_program(&src).expect("parse"));
    let key: Vec<u8> = (0..32).collect();
    let pt = hex16("00112233445566778899aabbccddeeff");
    let ct = hex16("8ea2b7ca516745bfeafc49904b496089");
    for fns in [&orig, &erased] {
        assert_eq!(cipher(fns, ENCRYPT, &key, &pt), ct);
        assert_eq!(cipher(fns, DECRYPT, &key, &ct), pt);
    }
}

#[test]
fn aesavs_gfsbox_keysbox_vartxt_mmt_encrypt() {
    for (name, n) in NIST_SETS {
        if name != "ECBVarKey256.rsp" {
            check_vectors(name, &rsp(name, n).0, ENCRYPT);
        }
    }
}

#[test]
fn aesavs_gfsbox_keysbox_vartxt_mmt_decrypt() {
    for (name, n) in NIST_SETS {
        if name != "ECBVarKey256.rsp" {
            check_vectors(name, &rsp(name, n).1, DECRYPT);
        }
    }
}

#[test]
fn aesavs_varkey_encrypt() {
    check_vectors("VarKey", &rsp("ECBVarKey256.rsp", 256).0, ENCRYPT);
}

#[test]
fn aesavs_varkey_decrypt() {
    check_vectors("VarKey", &rsp("ECBVarKey256.rsp", 256).1, DECRYPT);
}

/// The byte-oriented spec function must agree with the same single-block encrypt vectors.
#[test]
fn aesavs_gfsbox_keysbox_byte_oriented_spec() {
    let fns = load_fns();
    for (name, n) in [("ECBGFSbox256.rsp", 5), ("ECBKeySbox256.rsp", 16)] {
        for v in rsp(name, n).0 {
            let rk = call(&fns, "aes256_expand_key", vec![qbytes(&v.key)]);
            let got = call(&fns, "aes256_encrypt_block_spec", vec![rk, qbytes(&v.pt)]);
            assert_eq!(bytes_of(got), v.ct, "{name}");
        }
    }
}

// ---------------------------------------------------------------------------
// RustCrypto `aes` crate test suite
// ---------------------------------------------------------------------------

/// Upstream `aes256` / `aes256_enc`: the encrypt half of every NESSIE vector.
#[test]
fn rustcrypto_nessie_encrypt() {
    check_vectors("NESSIE", &nessie(), ENCRYPT);
}

/// Upstream `aes256` / `aes256_dec`: the decrypt half of every NESSIE vector.
#[test]
fn rustcrypto_nessie_decrypt() {
    check_vectors("NESSIE", &nessie(), DECRYPT);
}

/// Upstream `encrypt_test_inner` / `decrypt_test_inner`: 101 blocks (`block[0] ^= i`) processed
/// in parallel equal the same blocks processed one at a time. Upstream does this for every
/// vector; the evaluator is too slow for that, so the first and last NESSIE vectors are used.
#[test]
fn rustcrypto_multi_block_matches_single_block() {
    let fns = load_fns();
    let all = nessie();
    for v in [&all[0], &all[all.len() - 1]] {
        for (op, block) in [(ENCRYPT, &v.pt), (DECRYPT, &v.ct)] {
            let blocks: Vec<u8> = (0..101u8)
                .flat_map(|i| {
                    let mut b = block.clone();
                    b[0] ^= i;
                    b
                })
                .collect();
            let single: Vec<u8> = blocks
                .chunks(16)
                .flat_map(|b| cipher(&fns, op, &v.key, b))
                .collect();
            assert_eq!(cipher(&fns, op, &v.key, &blocks), single, "{op}");
        }
    }
}

// Round functions, built from the bitsliced primitives of the example.

fn pack(fns: &Fns, bytes: &[u8]) -> EvalValue {
    call(
        fns,
        "bitslice_pack",
        vec![qbytes(bytes), qint(bytes.len() / 16)],
    )
}

fn unpack(fns: &Fns, planes: EvalValue, blocks: usize) -> Vec<u8> {
    bytes_of(call(fns, "bitslice_unpack", vec![planes, qint(blocks)]))
}

fn layer(fns: &Fns, name: &str, planes: EvalValue, blocks: usize) -> EvalValue {
    let arg = if name.ends_with("sub_bytes_bs") {
        EvalValue::Int((1i128 << (16 * blocks)) - 1)
    } else {
        qint(blocks)
    };
    call(fns, name, vec![planes, arg])
}

fn round_fn(fns: &Fns, layers: &[&str], state: &[u8], round_keys: &[u8]) -> Vec<u8> {
    let blocks = state.len() / 16;
    let mut planes = pack(fns, state);
    for name in layers {
        planes = layer(fns, name, planes, blocks);
    }
    let planes = call(fns, "xor_planes", vec![planes, pack(fns, round_keys)]);
    unpack(fns, planes, blocks)
}

const CIPHER_ROUND: [&str; 3] = ["sub_bytes_bs", "shift_rows_bs", "mix_columns_bs"];
const EQUIV_INV_ROUND: [&str; 3] = [
    "inv_shift_rows_bs",
    "inv_sub_bytes_bs",
    "inv_mix_columns_bs",
];

/// `(start, k_sch, output)` from upstream `tests/hazmat.rs` (FIPS-197 Appendix C.1).
const CIPHER_ROUND_VECTORS: [[&str; 3]; 4] = [
    [
        "00102030405060708090a0b0c0d0e0f0",
        "d6aa74fdd2af72fadaa678f1d6ab76fe",
        "89d810e8855ace682d1843d8cb128fe4",
    ],
    [
        "89d810e8855ace682d1843d8cb128fe4",
        "b692cf0b643dbdf1be9bc5006830b3fe",
        "4915598f55e5d7a0daca94fa1f0a63f7",
    ],
    [
        "4915598f55e5d7a0daca94fa1f0a63f7",
        "b6ff744ed2c2c9bf6c590cbf0469bf41",
        "fa636a2825b339c940668a3157244d17",
    ],
    [
        "fa636a2825b339c940668a3157244d17",
        "47f7f7bc95353e03f96c32bcfd058dfd",
        "247240236966b3fa6ed2753288425b6c",
    ],
];

const EQUIV_INV_ROUND_VECTORS: [[&str; 3]; 4] = [
    [
        "7ad5fda789ef4e272bca100b3d9ff59f",
        "13aa29be9c8faff6f770f58000f7bf03",
        "54d990a16ba09ab596bbf40ea111702f",
    ],
    [
        "54d990a16ba09ab596bbf40ea111702f",
        "1362a4638f2586486bff5a76f7874a83",
        "3e1c22c0b6fcbf768da85067f6170495",
    ],
    [
        "3e1c22c0b6fcbf768da85067f6170495",
        "8d82fc749c47222be4dadc3e9c7810f5",
        "b458124c68b68a014b99f82e5f15554c",
    ],
    [
        "b458124c68b68a014b99f82e5f15554c",
        "72e3098d11c5de5f789dfe1578a2cccb",
        "e8dab6901477d4653ff7f5e2e747dd4f",
    ],
];

#[test]
fn rustcrypto_hazmat_round_function_vectors() {
    let fns = load_fns();
    for (layers, vectors) in [
        (&CIPHER_ROUND, &CIPHER_ROUND_VECTORS),
        (&EQUIV_INV_ROUND, &EQUIV_INV_ROUND_VECTORS),
    ] {
        // `*_round_fips197_vectors`: one block at a time.
        for [start, k_sch, output] in vectors {
            let got = round_fn(&fns, layers, &hex16(start), &hex16(k_sch));
            assert_eq!(got, hex16(output), "{layers:?}");
        }
        // `*_round_par_fips197_vectors`: 8 blocks (4 vectors twice), distinct round keys per
        // lane. The evaluator's 128-bit words hold at most 7 lanes, so as two 4-lane halves.
        let column = |i: usize| -> Vec<u8> { vectors.iter().flat_map(|v| hex16(v[i])).collect() };
        for _half in 0..2 {
            let got = round_fn(&fns, layers, &column(0), &column(1));
            assert_eq!(got, column(2), "parallel {layers:?}");
        }
    }
}

#[test]
fn rustcrypto_hazmat_mix_columns_vectors() {
    let fns = load_fns();
    for (name, input, output) in [
        (
            "mix_columns_bs",
            "6353e08c0960e104cd70b751bacad0e7",
            "5f72641557f5bc92f7be3b291db9f91a",
        ),
        (
            "inv_mix_columns_bs",
            "bd6e7c3df2b5779e0b61216e8b10b689",
            "4773b91ff72f354361cb018ea1e6cf2c",
        ),
    ] {
        let planes = layer(&fns, name, pack(&fns, &hex16(input)), 1);
        assert_eq!(unpack(&fns, planes, 1), hex16(output), "{name}");
    }
}

// ---------------------------------------------------------------------------
// Differential tests against `aes::Aes256`
// ---------------------------------------------------------------------------

fn oracle(key: &[u8], data: &[u8], decrypt: bool) -> Vec<u8> {
    let aes = Aes256::new_from_slice(key).expect("32-byte key");
    data.chunks(16)
        .flat_map(|chunk| {
            let mut block = aes::Block::try_from(chunk).expect("16-byte block");
            if decrypt {
                aes.decrypt_block(&mut block);
            } else {
                aes.encrypt_block(&mut block);
            }
            block.to_vec()
        })
        .collect()
}

/// Validates the vendored (mirrored / decoded) vector files independently of QME.
#[test]
fn vendored_vectors_agree_with_rustcrypto_aes() {
    let mut all = nessie();
    for (name, n) in NIST_SETS {
        let (enc, dec) = rsp(name, n);
        all.extend(enc);
        all.extend(dec);
    }
    for v in &all {
        assert_eq!(oracle(&v.key, &v.pt, false), v.ct);
        assert_eq!(oracle(&v.key, &v.ct, true), v.pt);
    }
}

#[test]
fn inverse_sbox_exhaustive_all_256_inputs() {
    let fns = load_fns();
    let inputs: Vec<u8> = (0..=255).collect();
    for chunk in inputs.chunks(16 * LANES) {
        let sub = layer(&fns, "sub_bytes_bs", pack(&fns, chunk), LANES);
        let back = layer(&fns, "inv_sub_bytes_bs", sub, LANES);
        assert_eq!(unpack(&fns, back, LANES), chunk);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn prop_encrypt_and_decrypt_match_rustcrypto_aes(
        key in prop::array::uniform32(any::<u8>()),
        blocks in prop::collection::vec(prop::array::uniform16(any::<u8>()), 1..=LANES),
    ) {
        let fns = load_fns();
        let data: Vec<u8> = blocks.concat();
        prop_assert_eq!(cipher(&fns, ENCRYPT, &key, &data), oracle(&key, &data, false));
        prop_assert_eq!(cipher(&fns, DECRYPT, &key, &data), oracle(&key, &data, true));
    }
}

// ---------------------------------------------------------------------------
// Constant-time audits of the decryption path
// ---------------------------------------------------------------------------

fn count_ifs(block: &Block) -> usize {
    block
        .stmts
        .iter()
        .map(|s| match s {
            Stmt::If {
                then_block,
                else_block,
                ..
            } => 1 + count_ifs(then_block) + else_block.as_ref().map_or(0, count_ifs),
            Stmt::For { body, .. } | Stmt::While { body, .. } => count_ifs(body),
            _ => 0,
        })
        .sum::<usize>()
        + match block.tail_expr.as_deref() {
            Some(Expr::Block(b) | Expr::Region { body: b, .. }) => count_ifs(b),
            _ => 0,
        }
}

#[test]
fn decryption_primitives_are_branch_free() {
    let prog = parse_program(&example_source()).expect("parse");
    let expected = [
        ("gf256_inv_bs", 0),
        ("xtime_bs", 0),
        ("inv_sub_bytes_bs", 0),
        ("inv_shift_rows_plane", 0),
        ("inv_shift_rows_bs", 0),
        ("inv_mix_columns_bs", 0),
        // Exactly one branch, on the public round number.
        (DECRYPT, 1),
    ];
    for (name, ifs) in expected {
        let f = prog
            .items
            .iter()
            .find_map(|item| match item {
                Item::Fn(f) if f.name == name => Some(f),
                _ => None,
            })
            .unwrap_or_else(|| panic!("missing fn {name}"));
        assert_eq!(count_ifs(&f.body), ifs, "{name}");
    }
}

/// Marks every key, data and state value in the cipher `secret` (loop counters stay public) and
/// requires the checker's constant-time pass to accept the result, for both directions.
#[test]
fn whole_cipher_type_checks_with_all_data_secret() {
    let src = example_source();
    let cipher_only = &src[..src.find("// Zero-arg demo").expect("demo marker")];
    let annotated: String = cipher_only
        .lines()
        .map(|line| {
            let public = ["predicate ", "op ", "word_idx", "byte_idx"];
            let line = if public.iter().any(|p| line.contains(p)) {
                line.to_string()
            } else {
                // Borrowed (`local`) and owned (`unique`) arrays alike carry key or state.
                line.replace(": unique Array<Int", ": secret unique Array<Int")
                    .replace(": local Array<Int", ": secret local Array<Int")
                    .replace("-> unique Array<Int", "-> secret unique Array<Int")
                    .replace(": Int", ": secret Int")
                    .replace("-> Int", "-> secret Int")
            };
            line + "\n"
        })
        .collect();
    assert!(annotated.contains("key: secret local Array<Int, 32>"));
    assert!(
        !annotated.contains(": local Array<Int") && !annotated.contains(": unique Array<Int"),
        "every array parameter and binding must have been marked `secret`"
    );
    let report = check_source(&annotated);
    assert!(report.is_ok(), "{:?}", report.diagnostics);
}
