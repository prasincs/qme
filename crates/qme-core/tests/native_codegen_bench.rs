//! Native Rust Codegen Parity, Zero-Byte Grade-0 Overhead, and Paired ABBA Runtime Benchmark Suite.
//!
//! 1. `compiled_qme_parity_across_10_real_programs`: Compiles 10 real `.qme` examples via
//!    `emit_rust_binary_source` + `rustc -C opt-level=3` and asserts exact output parity with `eval.rs`.
//! 2. `provable_zero_byte_grade0_binary_overhead`: Compiles `fe25519_mul.qme` with vs. without
//!    `obs { #probe(...); }` and asserts identical emitted Rust SHA-256 and `0 B` `.text` size diff.
//! 3. `paired_abba_native_runtime_benchmark_and_profile`: Runs paired ABBA trials comparing compiled
//!    `.qme` binaries against hand-written idiomatic Rust `-O3 -C target-cpu=native` baselines,
//!    printing a full runtime + `.text` size + x86-64 asm instruction count table.

use qme_core::codegen_rust::{
    IntWidth, RustCodegenOptions, emit_rust_binary_source, emit_rust_from_source,
};
use qme_core::lang::{build_fn_tables, eval_zero_arg_in_program, parse_program};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);
static BENCH_ISOLATION_LOCK: Mutex<()> = Mutex::new(());

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn examples_dir() -> PathBuf {
    repo_root().join("examples")
}

fn unique_temp_dir(tag: &str) -> PathBuf {
    let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let dir = std::env::temp_dir().join(format!("qme_native_codegen_{tag}_{pid}_{seq}"));
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn compile_rust_binary(rs_path: &Path, bin_path: &Path, native_cpu: bool) {
    compile_rust_binary_with(rs_path, bin_path, native_cpu, &[]);
}

fn compile_rust_binary_with(rs_path: &Path, bin_path: &Path, native_cpu: bool, extra: &[&str]) {
    let mut cmd = Command::new("rustc");
    cmd.arg("-C").arg("opt-level=3").args(extra);
    if native_cpu {
        cmd.arg("-C").arg("target-cpu=native");
    }
    cmd.arg("--edition=2024")
        .arg("-o")
        .arg(bin_path)
        .arg(rs_path);
    let out = cmd.output().expect("spawn rustc");
    assert!(
        out.status.success(),
        "rustc failed for {}:\nstdout:\n{}\nstderr:\n{}",
        rs_path.display(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

fn compile_rust_lib_asm(rs_path: &Path, asm_path: &Path, crate_name: &str) {
    let out = Command::new("rustc")
        .arg("--crate-type=lib")
        .arg("--crate-name")
        .arg(crate_name)
        .arg("-C")
        .arg("opt-level=3")
        .arg("-C")
        .arg("target-cpu=native")
        .arg("--edition=2024")
        .arg("--emit=asm")
        .arg("-o")
        .arg(asm_path)
        .arg(rs_path)
        .output()
        .expect("spawn rustc --emit=asm");
    assert!(
        out.status.success(),
        "rustc --emit=asm failed for {}:\nstderr:\n{}",
        rs_path.display(),
        String::from_utf8_lossy(&out.stderr)
    );
}

fn run_binary_stdout(bin_path: &Path) -> String {
    let out = Command::new(bin_path).output().expect("run compiled binary");
    assert!(
        out.status.success(),
        "binary {} failed:\nstdout:\n{}\nstderr:\n{}",
        bin_path.display(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

/// Reads the `.text` section size in bytes from an ELF binary using `readelf -W -S`.
fn read_elf_text_size_bytes(bin_path: &Path) -> u64 {
    let out = Command::new("readelf")
        .arg("-W")
        .arg("-S")
        .arg(bin_path)
        .output()
        .expect("spawn readelf");
    assert!(
        out.status.success(),
        "readelf failed for {}: {}",
        bin_path.display(),
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    for line in stdout.lines() {
        // Example row:
        //   [16] .text PROGBITS 0000000000006000 006000 03b4f1 00 AX 0 0 16
        if let Some(pos) = line.find(" .text ") {
            let after = &line[pos + " .text ".len()..];
            let cols: Vec<&str> = after.split_whitespace().collect();
            // cols: [Type, Addr, Off, Size, ...]
            if cols.len() >= 4
                && let Ok(sz) = u64::from_str_radix(cols[3], 16)
            {
                return sz;
            }
        }
    }
    panic!("could not locate `.text` section in readelf output for {}", bin_path.display());
}

/// Counts actual x86-64 instructions emitted for a given Rust function symbol in `rustc --emit=asm`.
fn count_asm_instructions_for_fn(asm_path: &Path, fn_name: &str) -> usize {
    let asm = fs::read_to_string(asm_path).expect("read asm file");
    let mangled_needle = format!("{}{}", fn_name.len(), fn_name);
    let mut in_fn = false;
    let mut count = 0usize;

    for raw_line in asm.lines() {
        let line = raw_line.trim();
        if !in_fn {
            if line.ends_with(':') && !line.starts_with('.') && line.contains(&mangled_needle) {
                in_fn = true;
                count = 0;
            }
            continue;
        }
        if line.starts_with(".cfi_endproc") || line.starts_with(".size") {
            if count > 0 {
                return count;
            }
            in_fn = false;
            continue;
        }
        if line.is_empty()
            || line.starts_with('.')
            || line.starts_with('#')
            || line.starts_with("//")
            || line.ends_with(':')
        {
            continue;
        }
        count += 1;
    }
    count
}

// ============================================================================
// Test 1: Compiled `.qme` Parity Across 10 Real Programs
// ============================================================================

#[test]
fn compiled_qme_parity_across_10_real_programs() {
    let _guard = BENCH_ISOLATION_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let dir = unique_temp_dir("parity10");
    let cases: &[(&str, &str, IntWidth)] = &[
        ("sieve_of_eratosthenes.qme", "demo_sieve_20", IntWidth::I64),
        ("fe25519_mul.qme", "demo_multiarch_fe25519", IntWidth::I128),
        ("ntt_kyber.qme", "demo_ntt_reduction_polymorphic", IntWidth::I64),
        ("aes256_consttime.qme", "demo_aes256_nist_fips197", IntWidth::I64),
        ("pdqsort_inplace_slices.qme", "demo_pdqsort_inplace", IntWidth::I64),
        ("tree_layout_poly.qme", "demo_boxless_tree_layouts", IntWidth::I64),
        ("splay_tree_arena.qme", "demo_splay_tree_arena", IntWidth::I64),
        ("fbip_rbtree.qme", "demo_fbip_rbtree", IntWidth::I64),
        ("clbg_fannkuch.qme", "demo_fannkuch_7", IntWidth::I64),
        ("clbg_binary_trees_arena.qme", "demo_binary_trees_6", IntWidth::I64),
    ];

    for (idx, (file_name, entry_fn, width)) in cases.iter().enumerate() {
        let qme_path = examples_dir().join(file_name);
        let src = fs::read_to_string(&qme_path)
            .unwrap_or_else(|e| panic!("read {}: {e}", qme_path.display()));

        // Reference pure evaluation via `eval.rs`
        let program = parse_program(&src).expect("parse program");
        let (_, erased_fns) = build_fn_tables(&program);
        let target_fn = erased_fns
            .get(*entry_fn)
            .unwrap_or_else(|| panic!("missing `{entry_fn}` in {file_name}"));
        let eval_val = eval_zero_arg_in_program(target_fn, &erased_fns)
            .unwrap_or_else(|e| panic!("eval `{entry_fn}` in {file_name}: {e}"));
        let eval_str = eval_val.to_string();

        // Native Rust codegen + `rustc -C opt-level=3`
        let opts = RustCodegenOptions {
            int_width: *width,
            fold_comptime: true,
            emit_forbid_unsafe: true,
            overflow: qme_core::codegen_rust::OverflowMode::Trap,
            extern_linkage: Default::default(),
        };
        let main_body = format!("println!(\"{{:?}}\", {entry_fn}());");
        let emitted = emit_rust_binary_source(&src, &main_body, &opts)
            .unwrap_or_else(|e| panic!("emit Rust for {file_name}: {e}"));

        let rs_path = dir.join(format!("case_{idx}_{entry_fn}.rs"));
        let bin_path = dir.join(format!("case_{idx}_{entry_fn}"));
        fs::write(&rs_path, &emitted.rust_source).expect("write emitted rust");
        compile_rust_binary(&rs_path, &bin_path, false);

        let native_out = run_binary_stdout(&bin_path);
        assert_eq!(
            native_out, eval_str,
            "parity mismatch for {file_name}::{entry_fn}: native `{native_out}` vs eval `{eval_str}`"
        );

        // Explicit reference assertions for the 2 new CLBG examples
        if *entry_fn == "demo_fannkuch_7" {
            assert_eq!(native_out, "(228, 16)");
        } else if *entry_fn == "demo_binary_trees_6" {
            assert_eq!(native_out, "4398");
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

// ============================================================================
// Test 2: Provable `0 B` Grade-0 Binary Overhead (`fe25519_mul.qme`)
// ============================================================================

#[test]
fn provable_zero_byte_grade0_binary_overhead() {
    let _guard = BENCH_ISOLATION_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let dir = unique_temp_dir("zero_byte_obs");
    let src_with_obs = fs::read_to_string(examples_dir().join("fe25519_mul.qme"))
        .expect("read fe25519_mul.qme");
    assert!(
        src_with_obs.contains("obs {"),
        "expected `obs {{ ... }}` in fe25519_mul.qme"
    );

    // Strip every `obs { ... }` line from the source.
    let src_without_obs: String = src_with_obs
        .lines()
        .filter(|line| !line.trim().starts_with("obs {"))
        .collect::<Vec<_>>()
        .join("\n")
        + "\n";
    assert!(
        !src_without_obs.contains("obs {"),
        "failed to strip obs blocks"
    );

    let opts = RustCodegenOptions {
        int_width: IntWidth::I128,
        fold_comptime: true,
        emit_forbid_unsafe: true,
        overflow: qme_core::codegen_rust::OverflowMode::Trap,
        extern_linkage: Default::default(),
    };
    let main_body = "println!(\"{:?}\", demo_multiarch_fe25519());";

    let emitted_with =
        emit_rust_binary_source(&src_with_obs, main_body, &opts).expect("emit with obs");
    let emitted_without =
        emit_rust_binary_source(&src_without_obs, main_body, &opts).expect("emit without obs");

    assert!(
        emitted_with.erased_obs_stmts > 0,
        "expected at least 1 erased obs stmt"
    );
    assert_eq!(emitted_without.erased_obs_stmts, 0);

    // 1. Byte-for-byte identical emitted Rust source & SHA-256
    assert_eq!(
        emitted_with.sha256_hex, emitted_without.sha256_hex,
        "Grade-0 erasure must produce identical SHA-256"
    );
    assert_eq!(emitted_with.rust_source, emitted_without.rust_source);

    // 2. Identical compiled `.text` binary size (`0 B` diff)
    let rs_with = dir.join("fe25519_with_obs.rs");
    let bin_with = dir.join("fe25519_with_obs");
    let rs_without = dir.join("fe25519_without_obs.rs");
    let bin_without = dir.join("fe25519_without_obs");
    fs::write(&rs_with, &emitted_with.rust_source).expect("write with obs");
    fs::write(&rs_without, &emitted_without.rust_source).expect("write without obs");

    compile_rust_binary(&rs_with, &bin_with, false);
    compile_rust_binary(&rs_without, &bin_without, false);

    let text_with = read_elf_text_size_bytes(&bin_with);
    let text_without = read_elf_text_size_bytes(&bin_without);
    let diff = text_with.abs_diff(text_without);
    assert_eq!(
        diff, 0,
        "expected 0 B `.text` overhead from Grade-0 obs blocks (with={text_with} B, without={text_without} B)"
    );

    let out_with = run_binary_stdout(&bin_with);
    let out_without = run_binary_stdout(&bin_without);
    assert_eq!(out_with, "(true, true, true)");
    assert_eq!(out_with, out_without);

    let _ = fs::remove_dir_all(&dir);
}

// ============================================================================
// Test 3: Paired ABBA Native Runtime Benchmark & Profile
// ============================================================================

struct BenchWorkload {
    label: &'static str,
    qme_file: &'static str,
    hot_fn: &'static str,
    int_width: IntWidth,
    qme_main: String,
    rust_baseline_lib: String,
    rust_main: String,
}

fn parse_checksum_and_ms(stdout: &str) -> (String, f64) {
    let mut parts = stdout.split_whitespace();
    let checksum = parts
        .next()
        .unwrap_or_else(|| panic!("missing checksum in `{stdout}`"))
        .to_string();
    let ns: u128 = parts
        .next()
        .unwrap_or_else(|| panic!("missing ns timing in `{stdout}`"))
        .parse()
        .unwrap_or_else(|e| panic!("invalid ns timing in `{stdout}`: {e}"));
    (checksum, (ns as f64) / 1_000_000.0)
}

fn median(mut xs: Vec<f64>) -> f64 {
    xs.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let n = xs.len();
    if n % 2 == 1 {
        xs[n / 2]
    } else {
        0.5 * (xs[n / 2 - 1] + xs[n / 2])
    }
}

fn build_workloads() -> Vec<BenchWorkload> {
    let is_release = !cfg!(debug_assertions);
    let (sieve_n, fe_muls, pdq_n, fann_n, bt_depth): (i64, usize, i64, i64, i64) = if is_release {
        (2_000_000, 20_000, 100_000, 10, 16)
    } else {
        (100_000, 1_000, 5_000, 8, 10)
    };

    // 1. Sieve of Eratosthenes
    let sieve_qme_main = format!(
        r#"
let n: i64 = std::hint::black_box({sieve_n}_i64);
let warm = sieve_inplace(n);
std::hint::black_box(&warm);
let t0 = std::time::Instant::now();
let flags = sieve_inplace(n);
let mut count: i64 = 0;
for i in 0..n {{
    if flags[i as usize] {{ count += 1; }}
}}
let elapsed = t0.elapsed().as_nanos();
println!("{{}} {{}}", std::hint::black_box(count), elapsed);
"#
    );
    let sieve_rust_lib = r#"
#![forbid(unsafe_code)]
pub fn sieve_inplace(n: i64) -> Vec<bool> {
    let mut flags = vec![true; n as usize];
    if n > 0 { flags[0] = false; }
    if n > 1 { flags[1] = false; }
    let mut p: i64 = 2;
    while p * p < n {
        let is_p_prime = flags[p as usize];
        if is_p_prime {
            let mut m = p * p;
            while m < n {
                flags[m as usize] = false;
                m += p;
            }
        }
        p += 1;
    }
    flags
}
"#
    .to_string();

    // 2. Radix-Polymorphic Curve25519 Multiplication (`fe25519_mul`)
    let fe_qme_main = format!(
        r#"
let radix: Vec<i128> = vec![51_i128, 51, 51, 51, 51];
let a0: Vec<i128> = vec![9_i128, 1234567, 7654321, 99999, 42];
let b0: Vec<i128> = vec![17_i128, 888888, 333333, 55555, 19];
let mut acc = a0.clone();
for _ in 0..200 {{
    acc = fe25519_mul(&radix, &acc, &b0);
}}
std::hint::black_box(&acc);
let mut cur = a0.clone();
let t0 = std::time::Instant::now();
for _ in 0..{fe_muls} {{
    cur = fe25519_mul(&radix, &cur, &b0);
}}
let elapsed = t0.elapsed().as_nanos();
let red = fe25519_reduce_canonical(&radix, cur);
let chk: i128 = red[0] ^ (red[1] << 1) ^ (red[2] << 2) ^ (red[3] << 3) ^ (red[4] << 4);
println!("{{}} {{}}", std::hint::black_box(chk), elapsed);
"#
    );
    let fe_rust_lib = r#"
#![forbid(unsafe_code)]
#[inline(always)]
fn carry_split(x: i128, w: i128) -> (i128, i128) {
    let wu = w as u32;
    let mask = (1_i128).wrapping_shl(wu).wrapping_sub(1_i128);
    (x & mask, x >> wu)
}

pub fn radix_offsets(radix: &[i128]) -> Vec<i128> {
    let k = radix.len();
    let mut offs = vec![0_i128; k];
    let mut acc = 0_i128;
    for i in 0..k {
        offs[i] = acc;
        acc += radix[i];
    }
    offs
}

pub fn pow2_factor(exp: i128) -> i128 {
    let mut v = 1_i128;
    for _ in 0..exp {
        v *= 2;
    }
    v
}

pub fn fe25519_carry_pass(radix: &[i128], mut h: Vec<i128>) -> Vec<i128> {
    let k = radix.len();
    for i in 0..k {
        let (lo, hi) = carry_split(h[i], radix[i]);
        h[i] = lo;
        if i + 1 < k {
            h[i + 1] += hi;
        } else {
            h[0] += hi * 19;
        }
    }
    let (lo0, hi0) = carry_split(h[0], radix[0]);
    h[0] = lo0;
    h[1] += hi0;
    h
}

pub fn fe25519_mul(radix: &[i128], a: &[i128], b: &[i128]) -> Vec<i128> {
    let k = radix.len();
    let offsets = radix_offsets(radix);
    let mut acc = vec![0_i128; k];
    for i in 0..k {
        for j in 0..k {
            let prod = a[i] * b[j];
            if i + j < k {
                let idx = i + j;
                let align = (offsets[i] + offsets[j]) - offsets[idx];
                let scale = pow2_factor(align);
                acc[idx] += prod * scale;
            } else {
                let idx = i + j - k;
                let align = (offsets[i] + offsets[j] - 255) - offsets[idx];
                let fold_scale = 19 * pow2_factor(align);
                acc[idx] += prod * fold_scale;
            }
        }
    }
    fe25519_carry_pass(radix, acc)
}

pub fn fe25519_reduce_canonical(radix: &[i128], raw: Vec<i128>) -> Vec<i128> {
    let k = radix.len();
    let mut h = fe25519_carry_pass(radix, raw);
    let mut q = 19_i128;
    for i in 0..k {
        let (_, hi) = carry_split(h[i] + q, radix[i]);
        q = hi;
    }
    let mut carry = 19 * q;
    for i in 0..k {
        let (lo, hi) = carry_split(h[i] + carry, radix[i]);
        h[i] = lo;
        carry = hi;
    }
    h
}
"#
    .to_string();

    // 3. In-Place PDQSort / Quicksort
    let pdq_qme_main = format!(
        r#"
let n: i64 = {pdq_n}_i64;
let mut seed: u64 = 0x9E37_79B9_7F4A_7C15;
let mut input: Vec<i64> = Vec::with_capacity(n as usize);
for _ in 0..n {{
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    input.push((seed as i64) >> 16);
}}
let warm = quicksort_range(input.clone(), 0, n - 1);
std::hint::black_box(&warm);
let data = input;
let t0 = std::time::Instant::now();
let sorted = quicksort_range(data, 0, n - 1);
let elapsed = t0.elapsed().as_nanos();
let ok = is_sorted_checked(&sorted);
let chk: i64 = (if ok {{ 1 }} else {{ 0 }}) ^ sorted[0] ^ sorted[(n / 2) as usize] ^ sorted[(n - 1) as usize];
println!("{{}} {{}}", std::hint::black_box(chk), elapsed);
"#
    );
    let pdq_rust_lib = r#"
#![forbid(unsafe_code)]
pub fn insertion_sort_range(mut a: Vec<i64>, lo: i64, hi: i64) -> Vec<i64> {
    let mut i = lo + 1;
    while i <= hi {
        let key = a[i as usize];
        let mut j = i - 1;
        while j >= lo && a[j as usize] > key {
            a[(j + 1) as usize] = a[j as usize];
            j -= 1;
        }
        a[(j + 1) as usize] = key;
        i += 1;
    }
    a
}

pub fn median3_value(arr: &[i64], lo: i64, mid: i64, hi: i64) -> i64 {
    let a = arr[lo as usize];
    let b = arr[mid as usize];
    let c = arr[hi as usize];
    if (a <= b && b <= c) || (c <= b && b <= a) {
        b
    } else if (b <= a && a <= c) || (c <= a && a <= b) {
        a
    } else {
        c
    }
}

pub fn hoare_partition(mut a: Vec<i64>, lo: i64, hi: i64) -> (i64, Vec<i64>) {
    let mid = lo + (hi - lo) / 2;
    let pivot = median3_value(&a, lo, mid, hi);
    let mut i = lo - 1;
    let mut j = hi + 1;
    loop {
        i += 1;
        while a[i as usize] < pivot {
            i += 1;
        }
        j -= 1;
        while a[j as usize] > pivot {
            j -= 1;
        }
        if i >= j {
            return (j, a);
        }
        a.swap(i as usize, j as usize);
    }
}

pub fn quicksort_range(arr: Vec<i64>, lo: i64, hi: i64) -> Vec<i64> {
    if lo >= hi {
        return arr;
    }
    if hi - lo <= 8 {
        return insertion_sort_range(arr, lo, hi);
    }
    let (p, mut a) = hoare_partition(arr, lo, hi);
    a = quicksort_range(a, lo, p);
    quicksort_range(a, p + 1, hi)
}

pub fn is_sorted_checked(arr: &[i64]) -> bool {
    arr.windows(2).all(|w| w[0] <= w[1])
}
"#
    .to_string();

    // 4. CLBG Fannkuch-Redux
    let fann_qme_main = format!(
        r#"
let n: i64 = std::hint::black_box({fann_n}_i64);
let warm = fannkuch_redux(std::hint::black_box(7_i64));
std::hint::black_box(warm);
let t0 = std::time::Instant::now();
let (chk, max_flips) = fannkuch_redux(n);
let elapsed = t0.elapsed().as_nanos();
println!("{{}},{{}} {{}}", std::hint::black_box(chk), std::hint::black_box(max_flips), elapsed);
"#
    );
    let fann_rust_lib = r#"
#![forbid(unsafe_code)]
pub fn fannkuch_redux(n: i64) -> (i64, i64) {
    let nu = n as usize;
    let mut perm = vec![0_i64; nu];
    let mut perm1: Vec<i64> = (0..n).collect();
    let mut count = vec![0_i64; nu];
    let mut max_flips = 0_i64;
    let mut checksum = 0_i64;
    let mut perm_count = 0_i64;
    let mut r = n;

    loop {
        while r != 1 {
            count[(r - 1) as usize] = r;
            r -= 1;
        }
        if perm1[0] != 0 {
            perm.copy_from_slice(&perm1);
            let mut flips = 0_i64;
            let mut k = perm[0];
            while k != 0 {
                let mut lo = 0_i64;
                let mut hi = k;
                while lo < hi {
                    perm.swap(lo as usize, hi as usize);
                    lo += 1;
                    hi -= 1;
                }
                flips += 1;
                k = perm[0];
            }
            if flips > max_flips {
                max_flips = flips;
            }
            if perm_count % 2 == 0 {
                checksum += flips;
            } else {
                checksum -= flips;
            }
        }
        perm_count += 1;
        loop {
            if r == n {
                return (checksum, max_flips);
            }
            let perm0 = perm1[0];
            let mut i = 0_i64;
            while i < r {
                perm1[i as usize] = perm1[(i + 1) as usize];
                i += 1;
            }
            perm1[r as usize] = perm0;
            count[r as usize] -= 1;
            if count[r as usize] > 0 {
                break;
            }
            r += 1;
        }
    }
}
"#
    .to_string();

    // 5. CLBG Binary-Trees Arena
    let bt_qme_main = format!(
        r#"
let d: i64 = std::hint::black_box({bt_depth}_i64);
let warm = stretch_and_check(std::hint::black_box(8_i64));
std::hint::black_box(warm);
let t0 = std::time::Instant::now();
let chk = stretch_and_check(d);
let elapsed = t0.elapsed().as_nanos();
println!("{{}} {{}}", std::hint::black_box(chk), elapsed);
"#
    );
    let bt_rust_lib = r#"
#![forbid(unsafe_code)]
pub fn make_tree_into(mut a: Vec<i64>, id: i64, depth: i64) -> Vec<i64> {
    let base = (2 * id) as usize;
    if depth == 0 {
        a[base] = -1;
        a[base + 1] = -1;
        return a;
    }
    let left_id = id + 1;
    let right_id = id + (1_i64 << depth);
    a[base] = left_id;
    a[base + 1] = right_id;
    a = make_tree_into(a, left_id, depth - 1);
    make_tree_into(a, right_id, depth - 1)
}

pub fn check_tree(arena: &[i64], id: i64) -> i64 {
    let left = arena[(2 * id) as usize];
    if left < 0 {
        return 1;
    }
    let right = arena[(2 * id + 1) as usize];
    1 + check_tree(arena, left) + check_tree(arena, right)
}

pub fn build_and_check_tree(depth: i64) -> i64 {
    let nodes = (1_i64 << (depth + 1)) - 1;
    let mut arena = vec![-1_i64; (2 * nodes) as usize];
    arena = make_tree_into(arena, 0, depth);
    check_tree(&arena, 0)
}

pub fn stretch_and_check(max_depth: i64) -> i64 {
    let min_depth = 4_i64;
    let effective_max = max_depth.max(min_depth + 2);
    let stretch_check = build_and_check_tree(effective_max + 1);
    let long_nodes = (1_i64 << (effective_max + 1)) - 1;
    let mut long_arena = vec![-1_i64; (2 * long_nodes) as usize];
    long_arena = make_tree_into(long_arena, 0, effective_max);
    let mut checksum = 0_i64;
    let mut d = min_depth;
    while d <= effective_max {
        let iterations = 1_i64 << (effective_max - d + min_depth);
        let mut depth_check = 0_i64;
        for _ in 0..iterations {
            depth_check += build_and_check_tree(d);
        }
        checksum += depth_check;
        d += 2;
    }
    stretch_check + checksum + check_tree(&long_arena, 0)
}
"#
    .to_string();

    vec![
        BenchWorkload {
            label: if is_release {
                "sieve N=2_000_000"
            } else {
                "sieve N=100_000 (debug)"
            },
            qme_file: "sieve_of_eratosthenes.qme",
            hot_fn: "sieve_inplace",
            int_width: IntWidth::I64,
            qme_main: sieve_qme_main.clone(),
            rust_baseline_lib: sieve_rust_lib,
            rust_main: sieve_qme_main,
        },
        BenchWorkload {
            label: if is_release {
                "fe25519_mul 20_000 muls"
            } else {
                "fe25519_mul 1_000 (debug)"
            },
            qme_file: "fe25519_mul.qme",
            hot_fn: "fe25519_mul",
            int_width: IntWidth::I128,
            qme_main: fe_qme_main.clone(),
            rust_baseline_lib: fe_rust_lib,
            rust_main: fe_qme_main,
        },
        BenchWorkload {
            label: if is_release {
                "pdqsort N=100_000"
            } else {
                "pdqsort N=5_000 (debug)"
            },
            qme_file: "pdqsort_inplace_slices.qme",
            hot_fn: "quicksort_range",
            int_width: IntWidth::I64,
            qme_main: pdq_qme_main.clone(),
            rust_baseline_lib: pdq_rust_lib,
            rust_main: pdq_qme_main,
        },
        BenchWorkload {
            label: if is_release {
                "clbg_fannkuch N=10"
            } else {
                "clbg_fannkuch N=8 (debug)"
            },
            qme_file: "clbg_fannkuch.qme",
            hot_fn: "fannkuch_redux",
            int_width: IntWidth::I64,
            qme_main: fann_qme_main.clone(),
            rust_baseline_lib: fann_rust_lib,
            rust_main: fann_qme_main,
        },
        BenchWorkload {
            label: if is_release {
                "clbg_binary_trees_arena d=16"
            } else {
                "clbg_binary_trees_arena d=10"
            },
            qme_file: "clbg_binary_trees_arena.qme",
            hot_fn: "stretch_and_check",
            int_width: IntWidth::I64,
            qme_main: bt_qme_main.clone(),
            rust_baseline_lib: bt_rust_lib,
            rust_main: bt_qme_main,
        },
    ]
}

#[test]
fn paired_abba_native_runtime_benchmark_and_profile() {
    let _guard = BENCH_ISOLATION_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let dir = unique_temp_dir("abba_bench");
    let workloads = build_workloads();
    let is_release = !cfg!(debug_assertions);
    let pairs = if is_release { 5usize } else { 3usize };

    println!();
    println!("==========================================================================================================================");
    println!(
        "  Core-QME Native Rust Codegen — Paired ABBA Runtime Benchmark & x86-64 Profile ({} pairs, -C opt-level=3 -C target-cpu=native)",
        pairs
    );
    println!("==========================================================================================================================");
    println!(
        "{:<30} | {:>10} | {:>10} | {:>8} | {:>12} | {:>12} | {:>14} | {:>14}",
        "Workload", "QME (ms)", "Rust (ms)", "Ratio", "vs unchecked", ".text (B)", "Asm Insns(Q/R)", "Checksum"
    );
    println!(
        "  Ratio = QME vs Rust built with `-C overflow-checks=on` (same overflow semantics, ADR-030; this is the guard)."
    );
    println!("  vs unchecked = QME vs release-mode wrapping Rust (informational: the price of trapping without a range proof).");
    println!("{}", "-".repeat(137));

    let mut slow_workloads = Vec::new();

    for (idx, w) in workloads.iter().enumerate() {
        let qme_src = fs::read_to_string(examples_dir().join(w.qme_file))
            .unwrap_or_else(|e| panic!("read {}: {e}", w.qme_file));
        let opts = RustCodegenOptions {
            int_width: w.int_width,
            fold_comptime: true,
            emit_forbid_unsafe: true,
            overflow: qme_core::codegen_rust::OverflowMode::Trap,
            extern_linkage: Default::default(),
        };

        // 1. Emit & compile standalone `.qme` native binary + library asm
        let qme_lib_emitted = emit_rust_from_source(&qme_src, &opts).expect("emit qme lib");
        let qme_bin_emitted =
            emit_rust_binary_source(&qme_src, &w.qme_main, &opts).expect("emit qme bin");

        let qme_lib_rs = dir.join(format!("w{idx}_qme_lib.rs"));
        let qme_lib_asm = dir.join(format!("w{idx}_qme_lib.s"));
        let qme_bin_rs = dir.join(format!("w{idx}_qme_bin.rs"));
        let qme_bin = dir.join(format!("w{idx}_qme_bin"));
        fs::write(&qme_lib_rs, &qme_lib_emitted.rust_source).expect("write qme lib");
        fs::write(&qme_bin_rs, &qme_bin_emitted.rust_source).expect("write qme bin");

        compile_rust_binary(&qme_bin_rs, &qme_bin, true);
        compile_rust_lib_asm(&qme_lib_rs, &qme_lib_asm, &format!("qme_w{idx}"));

        // 2. Emit & compile hand-written Rust baseline binary + library asm with identical flags
        let rust_lib_rs = dir.join(format!("w{idx}_rust_lib.rs"));
        let rust_lib_asm = dir.join(format!("w{idx}_rust_lib.s"));
        let rust_bin_rs = dir.join(format!("w{idx}_rust_bin.rs"));
        let rust_bin = dir.join(format!("w{idx}_rust_bin"));
        let rust_bin_src = format!("{}\nfn main() {{\n{}\n}}\n", w.rust_baseline_lib, w.rust_main);
        fs::write(&rust_lib_rs, &w.rust_baseline_lib).expect("write rust lib");
        fs::write(&rust_bin_rs, &rust_bin_src).expect("write rust bin");

        // QME traps on integer overflow (ADR-030), so the guard baseline does too. The
        // wrapping build is timed separately and reported, never used to pass or fail.
        compile_rust_binary_with(&rust_bin_rs, &rust_bin, true, &["-C", "overflow-checks=on"]);
        let rust_bin_unchecked = dir.join(format!("w{idx}_rust_bin_unchecked"));
        compile_rust_binary(&rust_bin_rs, &rust_bin_unchecked, true);
        compile_rust_lib_asm(&rust_lib_rs, &rust_lib_asm, &format!("rust_w{idx}"));

        // 3. Profile `.text` size and hot-function x86-64 asm instruction count
        let qme_text_bytes = read_elf_text_size_bytes(&qme_bin);
        let rust_text_bytes = read_elf_text_size_bytes(&rust_bin);
        let qme_asm_insns = count_asm_instructions_for_fn(&qme_lib_asm, w.hot_fn);
        let rust_asm_insns = count_asm_instructions_for_fn(&rust_lib_asm, w.hot_fn);

        // 4. Paired ABBA timing (A = QME, B = Rust -> A, B, B, A per pair)
        let mut qme_times = Vec::with_capacity(pairs * 2);
        let mut rust_times = Vec::with_capacity(pairs * 2);
        let mut expected_checksum = String::new();

        for p in 0..pairs {
            let order = if p % 2 == 0 {
                [true, false, false, true]
            } else {
                [false, true, true, false]
            };
            for is_qme in order {
                let out = if is_qme {
                    run_binary_stdout(&qme_bin)
                } else {
                    run_binary_stdout(&rust_bin)
                };
                let (chk, ms) = parse_checksum_and_ms(&out);
                if expected_checksum.is_empty() {
                    expected_checksum = chk;
                } else {
                    assert_eq!(
                        chk, expected_checksum,
                        "checksum mismatch on {} (is_qme={is_qme})",
                        w.label
                    );
                }
                if is_qme {
                    qme_times.push(ms);
                } else {
                    rust_times.push(ms);
                }
            }
        }

        let qme_med = median(qme_times);
        let rust_med = median(rust_times);
        let ratio = qme_med / rust_med.max(1e-9);
        let unchecked_med = median(
            (0..pairs * 2)
                .map(|_| {
                    let (chk, ms) = parse_checksum_and_ms(&run_binary_stdout(&rust_bin_unchecked));
                    assert_eq!(chk, expected_checksum, "unchecked baseline checksum on {}", w.label);
                    ms
                })
                .collect(),
        );
        let ratio_unchecked = qme_med / unchecked_med.max(1e-9);

        println!(
            "{:<30} | {:>10.3} | {:>10.3} | {:>7.3}x | {:>11.3}x | {:>5}/{:<6} | {:>6}/{:<7} | {:>14}",
            w.label,
            qme_med,
            rust_med,
            ratio,
            ratio_unchecked,
            qme_text_bytes,
            rust_text_bytes,
            qme_asm_insns,
            rust_asm_insns,
            expected_checksum
        );

        assert!(
            qme_asm_insns > 0 && rust_asm_insns > 0,
            "expected non-zero asm instruction counts for `{}` (qme={qme_asm_insns}, rust={rust_asm_insns})",
            w.hot_fn
        );

        if is_release && ratio > 1.15 {
            slow_workloads.push(format!(
                "{}: {:.3}x (QME {:.3} ms vs Rust {:.3} ms)",
                w.label, ratio, qme_med, rust_med
            ));
        }
    }
    println!("==========================================================================================================================");

    let _ = fs::remove_dir_all(&dir);
    assert!(
        slow_workloads.is_empty(),
        "native codegen slowdown exceeded guard:\n{}",
        slow_workloads.join("\n")
    );
}
