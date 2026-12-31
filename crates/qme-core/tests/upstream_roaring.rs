//! The `roaring` crate's own 32-bit bitmap test suite, run against `examples/roaring_bitmap.qme`.
//!
//! Ported from <https://github.com/RoaringBitmap/roaring-rs>, crate `roaring` **0.12.0**
//! (commit `f845305c4b6df310ad4aab9e355749c6badd56e4`, the published crate's `tests/`
//! directory), licensed **MIT OR Apache-2.0**. The two `.bin` files under `upstream/roaring/`
//! are its copies of the `RoaringFormatSpec` test data; `test_strange.txt` is the value list
//! of its `test_strange` test.
//!
//! **What runs where.** The `.qme` example is lowered to Rust by the QME backend at
//! `--int-width i128`, built once with `rustc -O`, and driven over a line protocol
//! (`upstream/roaring/driver.rs`). Every bitmap operation is an `rb_*` function written in
//! QME. The built-in evaluator is not used here: it copies an array on every read and caps a
//! call at 5M steps, so upstream's container sizes are out of its reach (one evaluator
//! cross-check of the new operations is at the end of this file).
//!
//! **How results are checked.** Each upstream assertion is kept. In addition, a bitmap read
//! back from QME is decoded from its raw containers, its structural invariants are checked,
//! and its contents are compared with a real `roaring::RoaringBitmap` built from the same
//! inputs.
//!
//! Upstream's `treemap_*.rs` files (64-bit `RoaringTreemap`) are not ported.

// A one-range list is the natural way to write "collect this range" below.
#![allow(clippy::single_range_in_vec_init)]

use proptest::collection::{btree_set, hash_set, vec};
use proptest::prelude::*;
use qme_core::codegen_rust::{IntWidth, RustCodegenOptions, emit_rust_binary_source};
use qme_core::lang::{
    EvalValue, build_fn_tables, check_source, eval_zero_arg_in_program, parse_program,
};
use roaring::RoaringBitmap;
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::ops::{Bound, Range, RangeBounds};
use std::path::PathBuf;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::OnceLock;

// ============================================================================
// Harness
// ============================================================================

fn example_source() -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/roaring_bitmap.qme");
    fs::read_to_string(path).expect("read roaring_bitmap.qme")
}

fn driver_binary() -> &'static PathBuf {
    static BINARY: OnceLock<PathBuf> = OnceLock::new();
    BINARY.get_or_init(|| {
        let src = example_source();
        let report = check_source(&src);
        assert!(report.is_ok(), "static check: {:?}", report.diagnostics);
        let opts = RustCodegenOptions {
            int_width: IntWidth::I128,
            ..RustCodegenOptions::default()
        };
        let emitted =
            emit_rust_binary_source(&src, include_str!("upstream/roaring/driver.rs"), &opts)
                .expect("emit Rust");
        let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
        let stem = format!("qme_upstream_roaring_{}", std::process::id());
        let source = dir.join(format!("{stem}.rs"));
        let binary = dir.join(&stem);
        fs::write(&source, &emitted.rust_source).expect("write emitted Rust");
        let rustc = Command::new("rustc")
            .args(["-C", "opt-level=3", "--edition=2024", "-o"])
            .arg(&binary)
            .arg(&source)
            .output()
            .expect("spawn rustc");
        assert!(
            rustc.status.success(),
            "rustc: {}",
            String::from_utf8_lossy(&rustc.stderr)
        );
        let _ = fs::remove_file(source);
        binary
    })
}

/// A bitmap living in the driver process.
#[derive(Clone, Copy, Debug)]
struct Bm(i128);

/// A QME `RbIter` (and the bitmap it walks) living in the driver process.
#[derive(Clone, Copy, Debug)]
struct It(i128);

/// Sorted, maximal, inclusive ranges: a canonical form for comparing contents.
type Ranges = Vec<(u64, u64)>;

struct Qme {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
    next_id: i128,
}

impl Drop for Qme {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn push_range(ranges: &mut Ranges, lo: u64, hi: u64) {
    match ranges.last_mut() {
        Some(last) if last.1 + 1 == lo => last.1 = hi,
        _ => ranges.push((lo, hi)),
    }
}

fn pairs(ranges: &[Range<u64>]) -> String {
    ranges
        .iter()
        .filter(|r| !r.is_empty())
        .map(|r| format!(" {} {}", r.start, r.end - 1))
        .collect()
}

fn singletons(values: impl IntoIterator<Item = u32>) -> Vec<Range<u64>> {
    values
        .into_iter()
        .map(|v| u64::from(v)..u64::from(v) + 1)
        .collect()
}

/// The reference bitmap: `collect()` of the chained ranges, as upstream writes it.
fn rr(ranges: &[Range<u64>]) -> RoaringBitmap {
    ranges
        .iter()
        .flat_map(|r| r.clone().map(|v| u32::try_from(v).expect("u32")))
        .collect()
}

fn roaring_ranges(bitmap: &RoaringBitmap) -> Ranges {
    let mut iter = bitmap.iter();
    let mut out = Ranges::new();
    while let Some(r) = iter.next_range() {
        push_range(&mut out, u64::from(*r.start()), u64::from(*r.end()));
    }
    out
}

impl Qme {
    fn start() -> Self {
        let mut child = Command::new(driver_binary())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("spawn driver");
        let input = child.stdin.take().expect("stdin");
        let output = BufReader::new(child.stdout.take().expect("stdout"));
        Qme {
            child,
            input,
            output,
            next_id: 0,
        }
    }

    fn call(&mut self, line: &str) -> Vec<i128> {
        writeln!(self.input, "{line}").expect("send command");
        let mut reply = String::new();
        let n = self.output.read_line(&mut reply).expect("read reply");
        assert!(
            n > 0,
            "QME driver died on command `{}` (see stderr)",
            &line[..line.len().min(200)]
        );
        reply
            .split_ascii_whitespace()
            .map(|p| p.parse().expect("integer reply"))
            .collect()
    }

    fn one(&mut self, line: &str) -> i128 {
        self.call(line)[0]
    }

    fn flag(&mut self, line: &str) -> bool {
        self.one(line) != 0
    }

    fn fresh(&mut self) -> i128 {
        self.next_id += 1;
        self.next_id
    }

    fn make(&mut self, command: &str, rest: &str) -> Bm {
        let id = self.fresh();
        self.call(&format!("{command} {id}{rest}"));
        Bm(id)
    }

    fn new_bm(&mut self) -> Bm {
        self.make("new", "")
    }

    fn full(&mut self) -> Bm {
        self.make("full", "")
    }

    /// `collect()` / `from_iter`: one QME `rb_insert` per value.
    fn collect(&mut self, ranges: &[Range<u64>]) -> Bm {
        let args = pairs(ranges);
        self.make("collect", &args)
    }

    /// `from_sorted_iter`: QME `rb_from_sorted`; `None` if the input is not strictly increasing.
    fn build_sorted(&mut self, ranges: &[Range<u64>]) -> Option<Bm> {
        let id = self.fresh();
        let ok = self.flag(&format!("sorted {id}{}", pairs(ranges)));
        ok.then_some(Bm(id))
    }

    fn insert(&mut self, b: Bm, v: u32) -> bool {
        self.flag(&format!("insert {} {v}", b.0))
    }

    fn remove(&mut self, b: Bm, v: u32) -> bool {
        self.flag(&format!("remove {} {v}", b.0))
    }

    fn contains(&mut self, b: Bm, v: u32) -> bool {
        self.flag(&format!("contains {} {v}", b.0))
    }

    /// QME `rb_bounds`: status and the inclusive limits (`(1, 0)` when the range is empty).
    fn bounds(&mut self, range: impl RangeBounds<u32>) -> (i128, i128, i128) {
        let encode = |b: Bound<&u32>| match b {
            Bound::Unbounded => (0, 0),
            Bound::Included(&v) => (1, v),
            Bound::Excluded(&v) => (2, v),
        };
        let (sk, s) = encode(range.start_bound());
        let (ek, e) = encode(range.end_bound());
        let r = self.call(&format!("bounds {sk} {s} {ek} {e}"));
        (r[0], r[1], r[2])
    }

    fn range_call(&mut self, command: &str, b: Bm, range: impl RangeBounds<u32>) -> i128 {
        let (_, lo, hi) = self.bounds(range);
        self.one(&format!("{command} {} {lo} {hi}", b.0))
    }

    fn insert_range(&mut self, b: Bm, range: impl RangeBounds<u32>) -> u64 {
        self.range_call("irange", b, range) as u64
    }

    fn remove_range(&mut self, b: Bm, range: impl RangeBounds<u32>) -> u64 {
        self.range_call("rrange", b, range) as u64
    }

    fn contains_range(&mut self, b: Bm, range: impl RangeBounds<u32>) -> bool {
        self.range_call("crange", b, range) != 0
    }

    fn range_cardinality(&mut self, b: Bm, range: impl RangeBounds<u32>) -> u64 {
        self.range_call("card", b, range) as u64
    }

    fn len(&mut self, b: Bm) -> u64 {
        self.one(&format!("len {}", b.0)) as u64
    }

    fn is_empty(&mut self, b: Bm) -> bool {
        self.flag(&format!("empty {}", b.0))
    }

    fn option(&mut self, line: &str) -> Option<u32> {
        let r = self.call(line);
        (r[0] != 0).then(|| u32::try_from(r[1]).expect("u32 reply"))
    }

    fn min(&mut self, b: Bm) -> Option<u32> {
        self.option(&format!("min {}", b.0))
    }

    fn max(&mut self, b: Bm) -> Option<u32> {
        self.option(&format!("max {}", b.0))
    }

    fn rank(&mut self, b: Bm, v: u32) -> u64 {
        self.one(&format!("rank {} {v}", b.0)) as u64
    }

    fn select(&mut self, b: Bm, k: u32) -> Option<u32> {
        self.option(&format!("select {} {k}", b.0))
    }

    fn op(&mut self, name: &str, a: Bm, b: Bm) -> Bm {
        let args = format!(" {} {}", a.0, b.0);
        self.make(name, &args)
    }

    /// `[intersection_len, union_len, difference_len, symmetric_difference_len]`.
    fn op_lens(&mut self, a: Bm, b: Bm) -> Vec<i128> {
        self.call(&format!("oplens {} {}", a.0, b.0))
    }

    fn is_subset(&mut self, a: Bm, b: Bm) -> bool {
        self.flag(&format!("subset {} {}", a.0, b.0))
    }

    fn is_disjoint(&mut self, a: Bm, b: Bm) -> bool {
        self.flag(&format!("disjoint {} {}", a.0, b.0))
    }

    fn eq(&mut self, a: Bm, b: Bm) -> bool {
        self.flag(&format!("eq {} {}", a.0, b.0))
    }

    fn clone_bm(&mut self, b: Bm) -> Bm {
        let args = format!(" {}", b.0);
        self.make("clone", &args)
    }

    fn optimize(&mut self, b: Bm) -> bool {
        self.flag(&format!("optimize {}", b.0))
    }

    fn remove_run_compression(&mut self, b: Bm) -> bool {
        self.flag(&format!("rmrun {}", b.0))
    }

    /// `(containers, values)` of one kind: 0 = array, 1 = bitmap, 2 = run.
    fn stats(&mut self, b: Bm, kind: u8) -> (u32, u64) {
        let r = self.call(&format!("stats {} {kind}", b.0));
        (r[0] as u32, r[1] as u64)
    }

    /// Decodes the raw QME containers, checking every structural invariant on the way.
    fn ranges(&mut self, b: Bm) -> Ranges {
        let raw = self.call(&format!("dump {}", b.0));
        let mut out = Ranges::new();
        let mut at = 0;
        let mut previous_key = -1;
        while at < raw.len() {
            let (key, kind, count, len) = (raw[at], raw[at + 1], raw[at + 2], raw[at + 3] as usize);
            let payload = &raw[at + 4..at + 4 + len];
            at += 4 + len;
            assert!(key > previous_key && key < 65_536, "bad key order at {key}");
            previous_key = key;
            assert!(count > 0, "empty container under key {key}");
            let base = key as u64 * 65_536;
            match kind {
                0 => {
                    assert_eq!(count as usize, len, "array length under key {key}");
                    assert!(len <= 4096, "oversized array under key {key}");
                    let mut previous = -1;
                    for &v in payload {
                        assert!(v > previous && v < 65_536, "unsorted array under key {key}");
                        previous = v;
                        push_range(&mut out, base + v as u64, base + v as u64);
                    }
                }
                1 => {
                    assert_eq!(len, 1024, "bitmap words under key {key}");
                    let mut ones = 0;
                    for (i, &word) in payload.iter().enumerate() {
                        let mut word = u64::try_from(word).expect("64-bit word");
                        ones += i128::from(word.count_ones());
                        while word != 0 {
                            let v = base + i as u64 * 64 + u64::from(word.trailing_zeros());
                            push_range(&mut out, v, v);
                            word &= word - 1;
                        }
                    }
                    assert_eq!(ones, count, "cached cardinality under key {key}");
                    assert!(count > 4096, "undemoted bitmap under key {key}");
                }
                2 => {
                    assert_eq!(2 * count as usize, len, "run payload under key {key}");
                    let mut previous_end = -2;
                    for run in payload.chunks(2) {
                        let (start, end) = (run[0], run[0] + run[1]);
                        assert!(
                            start > previous_end + 1 && run[1] >= 0 && end < 65_536,
                            "overlapping or adjacent runs under key {key}"
                        );
                        previous_end = end;
                        push_range(&mut out, base + start as u64, base + end as u64);
                    }
                }
                other => panic!("unknown container kind {other}"),
            }
        }
        out
    }

    /// The QME bitmap holds exactly the reference's values.
    #[track_caller]
    fn assert_matches(&mut self, b: Bm, reference: &RoaringBitmap) {
        let got = self.ranges(b);
        let want = roaring_ranges(reference);
        assert!(
            got == want,
            "QME bitmap differs from roaring: {} vs {} ranges, first {:?} vs {:?}",
            got.len(),
            want.len(),
            got.iter().zip(&want).find(|(g, w)| g != w),
            got.last(),
        );
    }

    /// Upstream `assert_eq!(a, b)`: QME equality agrees and so do the decoded contents.
    #[track_caller]
    fn assert_eq_bm(&mut self, a: Bm, b: Bm) {
        assert!(self.eq(a, b), "rb_eq is false");
        let (left, right) = (self.ranges(a), self.ranges(b));
        assert!(left == right, "rb_eq is true but contents differ");
    }

    /// Upstream `assert_ne!(a, b)`.
    #[track_caller]
    fn assert_ne_bm(&mut self, a: Bm, b: Bm) {
        assert!(!self.eq(a, b), "rb_eq is true");
    }

    // ---- iterators ---------------------------------------------------------

    fn iter(&mut self, b: Bm) -> It {
        let id = self.fresh();
        self.call(&format!("iter {id} {}", b.0));
        It(id)
    }

    /// `RoaringBitmap::range`: the error strings are upstream's panic messages.
    fn range(&mut self, b: Bm, range: impl RangeBounds<u32>) -> Result<It, &'static str> {
        let (status, lo, hi) = self.bounds(range);
        match status {
            2 => Err("range start is greater than range end"),
            3 => Err("range start and end are equal and excluded"),
            _ => {
                let it = self.iter(b);
                self.call(&format!("iadvance {} {lo}", it.0));
                self.call(&format!("iadvanceback {} {hi}", it.0));
                Ok(it)
            }
        }
    }

    fn next(&mut self, it: It) -> Option<u32> {
        self.option(&format!("inext {}", it.0))
    }

    fn next_back(&mut self, it: It) -> Option<u32> {
        self.option(&format!("inextback {}", it.0))
    }

    fn advance_to(&mut self, it: It, v: u32) {
        self.call(&format!("iadvance {} {v}", it.0));
    }

    fn advance_back_to(&mut self, it: It, v: u32) {
        self.call(&format!("iadvanceback {} {v}", it.0));
    }

    fn nth(&mut self, it: It, k: usize) -> Option<u32> {
        self.option(&format!("inth {} {k}", it.0))
    }

    fn nth_back(&mut self, it: It, k: usize) -> Option<u32> {
        self.option(&format!("inthback {} {k}", it.0))
    }

    /// `ExactSizeIterator::len`; `size_hint` is `(len, Some(len))`.
    fn ilen(&mut self, it: It) -> usize {
        self.one(&format!("ilen {}", it.0)) as usize
    }

    fn size_hint(&mut self, it: It) -> (usize, Option<usize>) {
        let n = self.ilen(it);
        (n, Some(n))
    }

    fn range_result(&mut self, line: &str) -> Option<std::ops::RangeInclusive<u32>> {
        let r = self.call(line);
        (r[0] != 0).then(|| (r[1] as u32)..=(r[2] as u32))
    }

    fn next_range(&mut self, it: It) -> Option<std::ops::RangeInclusive<u32>> {
        self.range_result(&format!("irangenext {}", it.0))
    }

    fn next_range_back(&mut self, it: It) -> Option<std::ops::RangeInclusive<u32>> {
        self.range_result(&format!("irangeback {}", it.0))
    }

    fn values(&mut self, line: &str) -> Vec<u32> {
        self.call(line)
            .into_iter()
            .map(|v| u32::try_from(v).expect("u32"))
            .collect()
    }

    fn next_many(&mut self, it: It, cap: usize) -> Vec<u32> {
        self.values(&format!("imany {} {cap}", it.0))
    }

    /// `it.by_ref().take(n).for_each(drop)`.
    fn skip(&mut self, it: It, n: usize) {
        self.call(&format!("iskip {} {n}", it.0));
    }

    /// Calls `next` until exhausted.
    fn drain(&mut self, it: It) -> Vec<u32> {
        self.values(&format!("idrain {}", it.0))
    }

    /// Calls `next_back` until exhausted.
    fn drain_back(&mut self, it: It) -> Vec<u32> {
        self.values(&format!("idrainback {}", it.0))
    }

    /// Alternates `next` and `next_back` (upstream's `outside_in`).
    fn drain_outside_in(&mut self, it: It) -> Vec<u32> {
        self.values(&format!("ioutsidein {}", it.0))
    }

    // ---- append / serialization -------------------------------------------

    /// `Ok(appended)` or `Err(valid_until)`.
    fn append(&mut self, b: Bm, values: &[u32]) -> Result<u64, u64> {
        let args: String = values.iter().map(|v| format!(" {v}")).collect();
        let r = self.call(&format!("append {}{args}", b.0));
        if r[0] != 0 {
            Ok(r[1] as u64)
        } else {
            Err(r[1] as u64)
        }
    }

    fn serialized_size(&mut self, b: Bm) -> usize {
        self.one(&format!("sersize {}", b.0)) as usize
    }

    fn serialize(&mut self, b: Bm) -> Vec<u8> {
        self.call(&format!("serialize {}", b.0))
            .into_iter()
            .map(|v| u8::try_from(v).expect("byte"))
            .collect()
    }

    /// `None` when QME rejects the input.
    fn deserialize(&mut self, bytes: &[u8]) -> Option<Bm> {
        let id = self.fresh();
        let args: String = bytes.iter().map(|v| format!(" {v}")).collect();
        let ok = self.flag(&format!("deserialize {id}{args}"));
        ok.then_some(Bm(id))
    }
}

// ============================================================================
// tests/lib.rs
// ============================================================================

/// `lib.rs::smoke`
#[test]
fn lib_smoke() {
    let q = &mut Qme::start();
    let bitmap = q.new_bm();
    assert_eq!(q.len(bitmap), 0);
    assert!(q.is_empty(bitmap));
    q.remove(bitmap, 0);
    assert_eq!(q.len(bitmap), 0);
    assert!(q.is_empty(bitmap));
    q.insert(bitmap, 1);
    assert!(q.contains(bitmap, 1));
    assert_eq!(q.len(bitmap), 1);
    assert!(!q.is_empty(bitmap));
    q.insert(bitmap, u32::MAX - 2);
    assert!(q.contains(bitmap, u32::MAX - 2));
    assert_eq!(q.len(bitmap), 2);
    q.insert(bitmap, u32::MAX);
    assert!(q.contains(bitmap, u32::MAX));
    assert_eq!(q.len(bitmap), 3);
    q.insert(bitmap, 2);
    assert!(q.contains(bitmap, 2));
    assert_eq!(q.len(bitmap), 4);
    q.remove(bitmap, 2);
    assert!(!q.contains(bitmap, 2));
    assert_eq!(q.len(bitmap), 3);
    assert!(!q.contains(bitmap, 0));
    assert!(q.contains(bitmap, 1));
    assert!(!q.contains(bitmap, 100));
    assert!(q.contains(bitmap, u32::MAX - 2));
    assert!(!q.contains(bitmap, u32::MAX - 1));
    assert!(q.contains(bitmap, u32::MAX));
}

/// `lib.rs::remove_range`
#[test]
fn lib_remove_range() {
    let q = &mut Qme::start();
    let ranges = [
        0u32,
        1,
        63,
        64,
        65,
        100,
        4096 - 1,
        4096,
        4096 + 1,
        65536 - 1,
        65536,
        65536 + 1,
    ];
    let full = q.collect(&[0..65537]);
    for (i, &a) in ranges.iter().enumerate() {
        for &b in &ranges[i..] {
            let bitmap = q.clone_bm(full);
            assert_eq!(q.remove_range(bitmap, a..b), u64::from(b - a));
            let kept = [0..u64::from(a), u64::from(b)..65537];
            let expected = q.build_sorted(&kept).expect("sorted");
            q.assert_eq_bm(bitmap, expected);
            q.assert_matches(bitmap, &rr(&kept));
        }
    }
}

/// `lib.rs::remove_range_array`
#[test]
fn lib_remove_range_array() {
    let q = &mut Qme::start();
    let bitmap = q.collect(&[0..1000]);
    for i in 0..1000 {
        assert_eq!(q.remove_range(bitmap, i..i), 0);
        assert_eq!(q.remove_range(bitmap, i..i + 1), 1);
    }

    let evens = singletons((0..1000).map(|x| x * 2));
    let bitmap = q.collect(&evens);
    for i in 0..1000 {
        assert_eq!(q.remove_range(bitmap, i * 2..(i + 1) * 2), 1);
    }

    let bitmap = q.collect(&[0..1000]);
    for i in 0..1000 / 2 {
        assert_eq!(q.remove_range(bitmap, i * 2..(i + 1) * 2), 2);
    }
}

/// `lib.rs::remove_range_bitmap`
#[test]
fn lib_remove_range_bitmap() {
    let q = &mut Qme::start();
    let bitmap = q.collect(&[0..4096 + 1000]);
    for i in 0..1000 {
        assert_eq!(q.remove_range(bitmap, i..i), 0);
        assert_eq!(q.remove_range(bitmap, i..i + 1), 1);
    }

    let evens = singletons((0..4096 + 1000).map(|x| x * 2));
    let bitmap = q.collect(&evens);
    for i in 0..1000 {
        assert_eq!(q.remove_range(bitmap, i * 2..(i + 1) * 2), 1);
    }

    let bitmap = q.collect(&[0..4096 + 1000]);
    for i in 0..1000 / 2 {
        assert_eq!(q.remove_range(bitmap, i * 2..(i + 1) * 2), 2);
    }

    let bitmap = q.collect(&[0..4096 + 1000]);
    for i in 0..1000 / 2 {
        assert_eq!(q.remove_range(bitmap, i * 2 + 1..(i + 1) * 2 + 1), 2);
    }
}

/// `lib.rs::to_bitmap`
#[test]
fn lib_to_bitmap() {
    let q = &mut Qme::start();
    let bitmap = q.collect(&[0..5000]);
    assert_eq!(q.len(bitmap), 5000);
    for i in 1..5000 {
        assert!(q.contains(bitmap, i));
    }
    assert!(!q.contains(bitmap, 5001));
}

/// `lib.rs::to_array`
#[test]
fn lib_to_array() {
    let q = &mut Qme::start();
    let bitmap = q.collect(&[0..5000]);
    for i in 3000..5000 {
        q.remove(bitmap, i);
    }
    assert_eq!(q.len(bitmap), 3000);
    for i in 0..3000 {
        assert!(q.contains(bitmap, i));
    }
    for i in 3000..5000 {
        assert!(!q.contains(bitmap, i));
    }
    q.assert_matches(bitmap, &rr(&[0..3000]));
}

/// `lib.rs::optimize_array`
#[test]
fn lib_optimize_array() {
    let q = &mut Qme::start();
    let bitmap = q.collect(&[0..1000]);
    assert!(q.optimize(bitmap));
    let bitmap = q.collect(&[0..5000]);
    assert!(q.optimize(bitmap));
}

/// `lib.rs::optimize_bitmap`
#[test]
fn lib_optimize_bitmap() {
    let q = &mut Qme::start();
    let bitmap = q.collect(&[0..5000]);
    assert!(q.optimize(bitmap));
    q.assert_matches(bitmap, &rr(&[0..5000]));
}

/// `lib.rs::remove_run_compression`
#[test]
fn lib_remove_run_compression() {
    let q = &mut Qme::start();
    let bitmap = q.collect(&[0..5000]);
    assert!(q.optimize(bitmap));
    assert!(q.remove_run_compression(bitmap));
    q.assert_matches(bitmap, &rr(&[0..5000]));
}

/// `lib.rs::optimize_run`
#[test]
fn lib_optimize_run() {
    let q = &mut Qme::start();
    let bitmap = q.collect(&[0..1000]);
    assert!(q.optimize(bitmap));
    assert!(!q.optimize(bitmap));
}

/// `lib.rs::statistics_array_count_remains_u32` (the `u32` field type itself is a Rust detail)
#[test]
fn lib_statistics_array_count() {
    let q = &mut Qme::start();
    let bitmap = q.collect(&[1..3, 65_536..65_537]);
    let (n_array_containers, n_values) = q.stats(bitmap, 0);
    assert_eq!(n_array_containers, 2);
    assert_eq!(n_values, 3);
}

/// `lib.rs::statistics_full_run`
#[test]
fn lib_statistics_full_run() {
    let q = &mut Qme::start();
    let bitmap = q.full();
    let expected: u64 = 1 << 32;
    assert_eq!(q.len(bitmap), expected);
    assert_eq!(q.stats(bitmap, 2).1, expected);
}

// ============================================================================
// union_with.rs, intersect_with.rs, difference_with.rs, symmetric_difference_with.rs
// ============================================================================

/// Upstream shape: `bitmap1 <op>= bitmap2; assert_eq!(bitmap1, bitmap3);`
#[track_caller]
fn check_op(op: &str, one: &[Range<u64>], two: &[Range<u64>], three: &[Range<u64>]) {
    let q = &mut Qme::start();
    let bitmap1 = q.collect(one);
    let bitmap2 = q.collect(two);
    let bitmap3 = q.collect(three);
    let result = q.op(op, bitmap1, bitmap2);
    q.assert_eq_bm(result, bitmap3);
    let (a, b) = (rr(one), rr(two));
    let reference = match op {
        "and" => &a & &b,
        "or" => &a | &b,
        "sub" => &a - &b,
        "xor" => &a ^ &b,
        other => panic!("unknown op {other}"),
    };
    assert_eq!(reference, rr(three));
    q.assert_matches(result, &reference);
}

macro_rules! op_tests {
    ($op:literal: $($(#[$doc:meta])* $name:ident: [$($a:expr),+], [$($b:expr),+], [$($c:expr),*];)+) => {
        $(
            $(#[$doc])*
            #[test]
            fn $name() {
                check_op($op, &[$($a),+], &[$($b),+], &[$($c),*]);
            }
        )+
    };
}

op_tests! { "or":
    /// `union_with.rs::array_to_array`
    union_array_to_array: [0..2000], [1000..3000], [0..3000];
    /// `union_with.rs::array_to_bitmap`
    union_array_to_bitmap: [0..4000], [4000..8000], [0..8000];
    /// `union_with.rs::array_and_bitmap`
    union_array_and_bitmap: [0..2000], [1000..8000], [0..8000];
    /// `union_with.rs::bitmap`
    union_bitmap: [0..12000], [6000..18000], [0..18000];
    /// `union_with.rs::bitmap_and_array`
    union_bitmap_and_array: [0..12000], [10000..13000], [0..13000];
    /// `union_with.rs::arrays`
    union_arrays:
        [0..2000, 1_000_000..1_002_000, 3_000_000..3_001_000],
        [1000..3000, 1_001_000..1_003_000, 2_000_000..2_001_000],
        [0..3000, 1_000_000..1_003_000, 2_000_000..2_001_000, 3_000_000..3_001_000];
    /// `union_with.rs::bitmaps`
    union_bitmaps:
        [0..6000, 1_000_000..1_012_000, 3_000_000..3_010_000],
        [3000..9000, 1_006_000..1_018_000, 2_000_000..2_010_000],
        [0..9000, 1_000_000..1_018_000, 2_000_000..2_010_000, 3_000_000..3_010_000];
}

op_tests! { "and":
    /// `intersect_with.rs::array`
    intersect_array: [0..2000], [1000..3000], [1000..2000];
    /// `intersect_with.rs::no_intersection`
    intersect_no_intersection: [0..2], [3..4], [];
    /// `intersect_with.rs::array_and_bitmap`
    intersect_array_and_bitmap: [0..2000], [1000..8000], [1000..2000];
    /// `intersect_with.rs::bitmap_to_bitmap`
    intersect_bitmap_to_bitmap: [0..12000], [6000..18000], [6000..12000];
    /// `intersect_with.rs::bitmap_to_array`
    intersect_bitmap_to_array: [0..6000], [3000..9000], [3000..6000];
    /// `intersect_with.rs::bitmap_and_array`
    intersect_bitmap_and_array: [0..12000], [7000..9000], [7000..9000];
    /// `intersect_with.rs::arrays`
    intersect_arrays:
        [0..2000, 1_000_000..1_002_000, 3_000_000..3_001_000],
        [1000..3000, 1_001_000..1_003_000, 2_000_000..2_001_000],
        [1000..2000, 1_001_000..1_002_000];
    /// `intersect_with.rs::bitmaps`
    intersect_bitmaps:
        [0..6000, 1_000_000..1_012_000, 3_000_000..3_010_000],
        [3000..9000, 1_006_000..1_018_000, 2_000_000..2_010_000],
        [3000..6000, 1_006_000..1_012_000];
}

op_tests! { "sub":
    /// `difference_with.rs::array`
    difference_array: [0..2000], [1000..3000], [0..1000];
    /// `difference_with.rs::no_difference`
    difference_no_difference: [1..3], [1..3], [];
    /// `difference_with.rs::array_and_bitmap`
    difference_array_and_bitmap: [0..2000], [1000..8000], [0..1000];
    /// `difference_with.rs::bitmap_to_bitmap`
    difference_bitmap_to_bitmap: [0..12000], [6000..18000], [0..6000];
    /// `difference_with.rs::bitmap_to_array`
    difference_bitmap_to_array: [0..6000], [3000..9000], [0..3000];
    /// `difference_with.rs::bitmap_and_array_to_bitmap`
    difference_bitmap_and_array_to_bitmap: [0..12000], [9000..12000], [0..9000];
    /// `difference_with.rs::bitmap_and_array_to_array`
    difference_bitmap_and_array_to_array: [0..6000], [3000..6000], [0..3000];
    /// `difference_with.rs::arrays`
    difference_arrays:
        [0..2000, 1_000_000..1_002_000, 2_000_000..2_001_000],
        [1000..3000, 1_001_000..1_003_000, 2_000_000..2_001_000],
        [0..1000, 1_000_000..1_001_000];
    /// `difference_with.rs::arrays_removing_one_whole_container`
    difference_arrays_removing_one_whole_container:
        [0..2000, 1_000_000..1_002_000, 2_000_000..2_001_000],
        [0..3000, 1_001_000..1_003_000, 2_000_000..2_001_000],
        [1_000_000..1_001_000];
    /// `difference_with.rs::bitmaps`
    difference_bitmaps:
        [0..6000, 1_000_000..1_012_000, 2_000_000..2_010_000],
        [3000..9000, 1_006_000..1_018_000, 2_000_000..2_010_000],
        [0..3000, 1_000_000..1_006_000];
}

op_tests! { "xor":
    /// `symmetric_difference_with.rs::array`
    symmetric_array: [0..2000], [1000..3000], [0..1000, 2000..3000];
    /// `symmetric_difference_with.rs::no_symmetric_difference`
    symmetric_no_symmetric_difference: [0..2], [0..2], [];
    /// `symmetric_difference_with.rs::array_and_bitmap`
    symmetric_array_and_bitmap: [0..2000], [1000..8000], [0..1000, 2000..8000];
    /// `symmetric_difference_with.rs::bitmap_to_bitmap`
    symmetric_bitmap_to_bitmap: [0..12000], [6000..18000], [0..6000, 12000..18000];
    /// `symmetric_difference_with.rs::bitmap_to_array`
    symmetric_bitmap_to_array: [0..6000], [2000..7000], [0..2000, 6000..7000];
    /// `symmetric_difference_with.rs::bitmap_and_array_to_bitmap`
    symmetric_bitmap_and_array_to_bitmap: [0..12000], [11000..14000], [0..11000, 12000..14000];
    /// `symmetric_difference_with.rs::bitmap_and_array_to_array`
    symmetric_bitmap_and_array_to_array: [0..6000], [3000..7000], [0..3000, 6000..7000];
    /// `symmetric_difference_with.rs::arrays`
    symmetric_arrays:
        [0..2000, 1_000_000..1_002_000, 3_000_000..3_001_000],
        [1000..3000, 1_001_000..1_003_000, 2_000_000..2_000_001],
        [0..1000, 1_000_000..1_001_000, 2000..3000, 1_002_000..1_003_000,
         2_000_000..2_000_001, 3_000_000..3_001_000];
    /// `symmetric_difference_with.rs::bitmaps`
    symmetric_bitmaps:
        [0..6000, 1_000_000..1_012_000, 3_000_000..3_010_000],
        [3000..7000, 1_006_000..1_018_000, 2_000_000..2_010_000],
        [0..3000, 1_000_000..1_006_000, 6000..7000, 1_012_000..1_018_000,
         2_000_000..2_010_000, 3_000_000..3_010_000];
}

// ============================================================================
// is_subset.rs, is_disjoint.rs
// ============================================================================

#[track_caller]
fn check_subset(sup: &[Range<u64>], sub: &[Range<u64>], expected: bool) {
    let q = &mut Qme::start();
    let (sup_q, sub_q) = (q.collect(sup), q.collect(sub));
    assert_eq!(rr(sub).is_subset(&rr(sup)), expected);
    assert_eq!(q.is_subset(sub_q, sup_q), expected);
}

#[track_caller]
fn check_disjoint(one: &[Range<u64>], two: &[Range<u64>], expected: bool) {
    let q = &mut Qme::start();
    let (a, b) = (q.collect(one), q.collect(two));
    assert_eq!(rr(one).is_disjoint(&rr(two)), expected);
    assert_eq!(q.is_disjoint(a, b), expected);
}

macro_rules! relation_tests {
    ($check:ident: $($(#[$doc:meta])* $name:ident: [$($a:expr),+], [$($b:expr),+], $want:literal;)+) => {
        $(
            $(#[$doc])*
            #[test]
            fn $name() {
                $check(&[$($a),+], &[$($b),+], $want);
            }
        )+
    };
}

relation_tests! { check_subset:
    /// `is_subset.rs::array_not`
    subset_array_not: [0..2000], [1000..3000], false;
    /// `is_subset.rs::array`
    subset_array: [0..4000], [2000..3000], true;
    /// `is_subset.rs::array_bitmap_not`
    subset_array_bitmap_not: [0..2000], [1000..15000], false;
    /// `is_subset.rs::bitmap_not`
    subset_bitmap_not: [0..6000], [4000..10000], false;
    /// `is_subset.rs::bitmap`
    subset_bitmap: [0..20000], [5000..15000], true;
    /// `is_subset.rs::bitmap_array_not`
    subset_bitmap_array_not: [0..20000], [19000..21000], false;
    /// `is_subset.rs::bitmap_array`
    subset_bitmap_array: [0..20000], [18000..20000], true;
    /// `is_subset.rs::arrays_not`
    subset_arrays_not:
        [0..2000, 1_000_000..1_002_000],
        [100_000..102_000, 1_100_000..1_102_000], false;
    /// `is_subset.rs::arrays`
    subset_arrays: [0..3000, 100_000..103_000], [0..2000, 100_000..102_000], true;
    /// `is_subset.rs::bitmaps_not`
    subset_bitmaps_not:
        [0..6000, 1_000_000..1_006_000, 2_000_000..2_010_000],
        [100_000..106_000, 1_100_000..1_106_000], false;
    /// `is_subset.rs::bitmaps`
    subset_bitmaps: [0..1_000_000, 2_000_000..2_010_000], [0..10_000, 500_000..510_000], true;
}

relation_tests! { check_disjoint:
    /// `is_disjoint.rs::array`
    disjoint_array: [0..2000], [4000..6000], true;
    /// `is_disjoint.rs::array_not`
    disjoint_array_not: [0..4000], [2000..6000], false;
    /// `is_disjoint.rs::bitmap`
    disjoint_bitmap: [0..6000], [10000..16000], true;
    /// `is_disjoint.rs::bitmap_not`
    disjoint_bitmap_not: [0..10000], [5000..15000], false;
    /// `is_disjoint.rs::arrays`
    disjoint_arrays:
        [0..2000, 1_000_000..1_002_000, 2_000_000..2_002_000],
        [100_000..102_000, 1_100_000..1_102_000], true;
    /// `is_disjoint.rs::arrays_not`
    disjoint_arrays_not:
        [0..2_000, 1_000_000..1_002_000, 2_000_000..2_002_000],
        [100_000..102_000, 1_001_000..1_003_000], false;
    /// `is_disjoint.rs::bitmaps`
    disjoint_bitmaps:
        [0..6000, 1_000_000..1_006_000, 2_000_000..2_006_000],
        [100_000..106_000, 1_100_000..1_106_000], true;
    /// `is_disjoint.rs::bitmaps_not`
    disjoint_bitmaps_not:
        [0..6000, 1_000_000..1_006_000, 2_000_000..2_006_000],
        [100_000..106_000, 1_004_000..1_008_000], false;
}

// ============================================================================
// rank.rs, select.rs
// ============================================================================

/// `rank.rs::rank`
#[test]
fn rank_rank() {
    let q = &mut Qme::start();
    let bitmap = q.build_sorted(&[0..2000]).expect("sorted");
    q.insert_range(bitmap, 200_000..210_000);

    assert_eq!(q.rank(bitmap, 80_000), 2000);
    assert_eq!(q.rank(bitmap, u32::MAX), 12_000);

    assert_eq!(q.rank(bitmap, 0), 1);
    assert_eq!(q.rank(bitmap, 100), 101);
    assert_eq!(q.rank(bitmap, 2000), 2000);

    assert_eq!(q.rank(bitmap, 200_000), 2001);
    assert_eq!(q.rank(bitmap, 210_000), 12_000);
}

/// `rank.rs::rank_array`
#[test]
fn rank_array() {
    let q = &mut Qme::start();
    let bitmap = q.build_sorted(&[0..2000]).expect("sorted");
    for (value, expected) in [
        (u32::MAX, 2000),
        (0, 1),
        (100, 101),
        (2000, 2000),
        (3000, 2000),
    ] {
        assert_eq!(q.rank(bitmap, value), expected, "rank({value})");
    }
}

/// `rank.rs::rank_bitmap`
#[test]
fn rank_bitmap() {
    let q = &mut Qme::start();
    let bitmap = q.build_sorted(&[0..5000]).expect("sorted");
    for (value, expected) in [
        (0, 1),
        (63, 64),
        (65535, 5000),
        (65472, 5000),
        (1, 2),
        (100, 101),
        (1000, 1001),
        (4999, 5000),
    ] {
        assert_eq!(q.rank(bitmap, value), expected, "rank({value})");
    }
}

proptest! {
    /// `rank.rs::proptest_rank`
    #[test]
    fn rank_proptest(
        values in btree_set(..=262_143_u32, ..=1000),
        checks in vec(..=262_143_u32, ..=100)
    ) {
        let q = &mut Qme::start();
        let bitmap = q.build_sorted(&singletons(values.iter().copied())).expect("sorted");
        for i in checks {
            let expected = values.iter().take_while(|&&x| x <= i).count() as u64;
            prop_assert_eq!(q.rank(bitmap, i), expected);
        }
    }
}

/// `select.rs::select`
#[test]
fn select_select() {
    let q = &mut Qme::start();
    let bitmap = q.collect(&[0..2000]);
    assert_eq!(q.select(bitmap, 0), Some(0));
}

/// `select.rs::select_array`
#[test]
fn select_array() {
    let q = &mut Qme::start();
    let bitmap = q.collect(&[0..2000]);
    for (k, expected) in [
        (0, Some(0)),
        (100, Some(100)),
        (1000, Some(1000)),
        (1999, Some(1999)),
        (2000, None),
    ] {
        assert_eq!(q.select(bitmap, k), expected, "select({k})");
    }
}

/// `select.rs::select_bitmap`
#[test]
fn select_bitmap() {
    let q = &mut Qme::start();
    let bitmap = q.collect(&[0..100_000]);
    for k in [0, 63, 1000, 65535] {
        assert_eq!(q.select(bitmap, k), Some(k));
    }
}

/// `select.rs::select_empty`
#[test]
fn select_empty() {
    let q = &mut Qme::start();
    let bitmap = q.new_bm();
    for k in [0, 1024, u32::MAX] {
        assert_eq!(q.select(bitmap, k), None);
    }
}

proptest! {
    /// `select.rs::proptest_select`
    #[test]
    fn select_proptest(values in btree_set(any::<u32>(), 1000)) {
        let q = &mut Qme::start();
        let bitmap = q.build_sorted(&singletons(values.iter().copied())).expect("sorted");
        for (i, value) in values.iter().copied().enumerate() {
            prop_assert_eq!(q.select(bitmap, i as u32), Some(value));
        }
    }
}

// ============================================================================
// push.rs (the `append_tree` test is for `RoaringTreemap`)
// ============================================================================

/// `push.rs::append`
#[test]
fn push_append() {
    let q = &mut Qme::start();
    let thirteens = singletons((0..1_000_000).map(|x| 13 * x));
    let small = singletons([1, 2, 4, 5, 7, 8, 9]);
    for values in [thirteens, small] {
        let rb1 = q.collect(&values);
        let rb2 = q.build_sorted(&values).expect("sorted");

        let (i1, i2) = (q.iter(rb1), q.iter(rb2));
        assert!(q.drain(i1) == q.drain(i2));
        assert_eq!(q.len(rb1), q.len(rb2));
        assert_eq!(q.min(rb1), q.min(rb2));
        assert_eq!(q.max(rb1), q.max(rb2));
        assert_eq!(q.is_empty(rb1), q.is_empty(rb2));
        q.assert_eq_bm(rb1, rb2);
        q.assert_matches(rb1, &rr(&values));
    }
}

/// `push.rs::append_empty`
#[test]
fn push_append_empty() {
    let q = &mut Qme::start();
    let bitmap = q.new_bm();
    assert_eq!(q.append(bitmap, &[]), Ok(0));
}

/// `push.rs::append_error`
#[test]
fn push_append_error() {
    let q = &mut Qme::start();
    let bitmap = q.collect(&[100..101]);
    assert_eq!(q.append(bitmap, &[10, 20, 0]), Err(0));
    let bitmap = q.collect(&[100..101]);
    assert_eq!(q.append(bitmap, &[200, 201, 201]), Err(2));
    q.assert_matches(bitmap, &rr(&[100..101, 200..202]));
}

// ============================================================================
// clone.rs
// ============================================================================

#[track_caller]
fn check_clone(ranges: &[Range<u64>], optimize: bool) {
    let q = &mut Qme::start();
    let original = q.collect(ranges);
    if optimize {
        q.optimize(original);
    }
    let clone = q.clone_bm(original);
    q.assert_eq_bm(clone, original);
    q.assert_matches(clone, &rr(ranges));
}

/// `clone.rs::array`
#[test]
fn clone_array() {
    check_clone(&[0..2000], false);
}

/// `clone.rs::bitmap`
#[test]
fn clone_bitmap() {
    check_clone(&[0..6000], false);
}

/// `clone.rs::arrays`
#[test]
fn clone_arrays() {
    check_clone(
        &[0..2000, 1_000_000..1_002_000, 2_000_000..2_001_000],
        false,
    );
}

/// `clone.rs::bitmaps`
#[test]
fn clone_bitmaps() {
    check_clone(
        &[0..6000, 1_000_000..1_012_000, 2_000_000..2_010_000],
        false,
    );
}

/// `clone.rs::runs`
#[test]
fn clone_runs() {
    check_clone(&[0..6000, 1_000_000..1_012_000, 2_000_000..2_010_000], true);
}

// ============================================================================
// size_hint.rs
// ============================================================================

#[track_caller]
fn check_size_hint(ranges: &[Range<u64>], optimize: bool, total: usize, takes: &[usize]) {
    let q = &mut Qme::start();
    let bitmap = q.collect(ranges);
    if optimize {
        q.optimize(bitmap);
    }
    let iter = q.iter(bitmap);
    let mut left = total;
    assert_eq!((left, Some(left)), q.size_hint(iter));
    for &n in takes {
        q.skip(iter, n);
        left -= n;
        assert_eq!((left, Some(left)), q.size_hint(iter));
    }
    q.drain(iter);
    assert_eq!((0, Some(0)), q.size_hint(iter));
}

/// `size_hint.rs::array`
#[test]
fn size_hint_array() {
    check_size_hint(&[0..2000], false, 2000, &[1000]);
}

/// `size_hint.rs::bitmap`
#[test]
fn size_hint_bitmap() {
    check_size_hint(&[0..6000], false, 6000, &[3000]);
}

/// `size_hint.rs::run`
#[test]
fn size_hint_run() {
    check_size_hint(&[0..6000], true, 6000, &[3000]);
}

/// `size_hint.rs::arrays`
#[test]
fn size_hint_arrays() {
    let ranges = [0..2000, 1_000_000..1_002_000, 2_000_000..2_001_000];
    check_size_hint(&ranges, false, 5000, &[3000]);
}

/// `size_hint.rs::bitmaps`
#[test]
fn size_hint_bitmaps() {
    let ranges = [0..6000, 1_000_000..1_012_000, 2_000_000..2_010_000];
    check_size_hint(&ranges, false, 28000, &[2000, 5000, 20000]);
}

/// `size_hint.rs::runs`
#[test]
fn size_hint_runs() {
    let ranges = [0..2000, 1_000_000..1_002_000, 2_000_000..2_001_000];
    check_size_hint(&ranges, true, 5000, &[3000]);
}

// ============================================================================
// range_checks.rs
// ============================================================================

/// `range_checks.rs::u32_max`
#[test]
fn range_checks_u32_max() {
    let q = &mut Qme::start();
    let bitmap = q.new_bm();
    q.insert(bitmap, u32::MAX);
    assert!(q.contains_range(bitmap, u32::MAX..=u32::MAX));
    assert!(!q.contains_range(bitmap, u32::MAX - 1..=u32::MAX));

    q.insert_range(bitmap, 4_000_000_000..);
    assert!(q.contains_range(bitmap, 4_000_000_000..));
    assert!(q.contains_range(bitmap, 4_000_000_000..u32::MAX));
    assert!(q.contains_range(bitmap, 4_000_000_000..=u32::MAX));
    assert!(q.contains_range(bitmap, 4_100_000_000..=u32::MAX));
}

proptest! {
    /// `range_checks.rs::proptest_range`
    #[test]
    fn range_checks_proptest_range(
        start in ..=262_143_u32,
        len in ..=262_143_u32,
        extra in hash_set(..=462_143_u32, ..=100),
    ) {
        let q = &mut Qme::start();
        let end = start + len;
        let range = start..end;
        let inverse_empty_range = (start + len)..start;

        let bitmap = q.new_bm();
        q.insert_range(bitmap, range.clone());
        prop_assert!(q.contains_range(bitmap, range.clone()));
        prop_assert!(q.contains_range(bitmap, inverse_empty_range.clone()));
        prop_assert_eq!(q.range_cardinality(bitmap, range.clone()) as usize, range.len());

        for &val in &extra {
            q.insert(bitmap, val);
            prop_assert!(q.contains_range(bitmap, range.clone()));
            prop_assert!(q.contains_range(bitmap, inverse_empty_range.clone()));
            prop_assert_eq!(q.range_cardinality(bitmap, range.clone()) as usize, range.len());
        }

        for (i, &val) in extra.iter().filter(|x| range.contains(x)).enumerate() {
            q.remove(bitmap, val);
            prop_assert!(!q.contains_range(bitmap, range.clone()));
            prop_assert!(q.contains_range(bitmap, inverse_empty_range.clone()));
            prop_assert_eq!(
                q.range_cardinality(bitmap, range.clone()) as usize,
                range.len() - i - 1
            );
        }
    }

    /// `range_checks.rs::proptest_range_boundaries`
    #[test]
    fn range_checks_proptest_range_boundaries(
        start in 1..=262_143_u32,
        len in 1..=262_143_u32,
    ) {
        let q = &mut Qme::start();
        let bitmap = q.new_bm();
        let end = start + len;
        let half = start + len / 2;
        q.insert_range(bitmap, start..end);

        prop_assert!(q.contains_range(bitmap, start..end));

        prop_assert!(q.contains_range(bitmap, start + 1..end));
        prop_assert!(q.contains_range(bitmap, start..end - 1));
        prop_assert!(q.contains_range(bitmap, start + 1..end - 1));

        prop_assert!(!q.contains_range(bitmap, start - 1..end));
        prop_assert!(!q.contains_range(bitmap, start - 1..end - 1));
        prop_assert!(!q.contains_range(bitmap, start..end + 1));
        prop_assert!(!q.contains_range(bitmap, start + 1..end + 1));
        prop_assert!(!q.contains_range(bitmap, start - 1..end + 1));

        prop_assert!(!q.contains_range(bitmap, start - 1..half));
        prop_assert!(!q.contains_range(bitmap, half..end + 1));
    }
}

// ============================================================================
// iter.rs
// (`from_iter` — by-value vs by-reference `FromIterator` — and `outside_in_iterator`, which
// only tests upstream's own adapter, have no QME counterpart.)
// ============================================================================

/// `clone = from_iter(&original)` and `clone2 = from_iter(original.clone())`.
#[track_caller]
fn check_from_iter(ranges: &[Range<u64>]) {
    let q = &mut Qme::start();
    let original = q.collect(ranges);
    let walk = q.iter(original);
    let values = q.drain(walk);
    let clone = q.collect(&singletons(values));
    let owned = q.clone_bm(original);
    let walk = q.iter(owned);
    let values = q.drain(walk);
    let clone2 = q.collect(&singletons(values));
    q.assert_eq_bm(clone, original);
    q.assert_eq_bm(clone2, original);
    q.assert_matches(clone, &rr(ranges));
}

/// `iter.rs::range`
#[test]
fn iter_range_from_iter() {
    check_from_iter(&[0..2000]);
}

/// `iter.rs::array`
#[test]
fn iter_array() {
    let q = &mut Qme::start();
    let original = q.collect(&[0..5]);
    let clone = q.collect(&singletons([0, 1, 2, 3, 4]));
    q.assert_eq_bm(clone, original);
}

/// `iter.rs::bitmap`
#[test]
fn iter_bitmap() {
    check_from_iter(&[0..100_000]);
}

/// `iter.rs::arrays`
#[test]
fn iter_arrays() {
    check_from_iter(&[0..2000, 1_000_000..1_002_000, 2_000_000..2_001_000]);
}

/// `iter.rs::bitmaps`
#[test]
fn iter_bitmaps() {
    check_from_iter(&[0..100_000, 1_000_000..1_012_000, 2_000_000..2_010_000]);
}

proptest! {
    /// `iter.rs::iter` and `iter.rs::fold` (a `fold` is repeated `next`)
    #[test]
    fn iter_iter_and_fold(values in btree_set(any::<u32>(), ..=10_000)) {
        let q = &mut Qme::start();
        let bitmap = q.build_sorted(&singletons(values.iter().copied())).expect("sorted");
        let walk = q.iter(bitmap);
        prop_assert!(q.drain(walk).into_iter().eq(values));
        prop_assert_eq!(q.next(walk), None);
    }

    /// `iter.rs::nth`
    #[test]
    fn iter_nth(values in btree_set(any::<u32>(), ..=10_000), nth in 0..10_005usize) {
        let q = &mut Qme::start();
        let bitmap = q.build_sorted(&singletons(values.iter().copied())).expect("sorted");
        let orig_iter = q.iter(bitmap);
        let iter = q.iter(bitmap);

        q.skip(orig_iter, nth);
        let expected = q.next(orig_iter);
        prop_assert_eq!(expected, q.nth(iter, nth));
        let expected_next = q.next(orig_iter);
        prop_assert_eq!(expected_next, q.next(iter));

        let mut val_iter = values.into_iter();
        prop_assert_eq!(expected, val_iter.nth(nth));
        prop_assert_eq!(expected_next, val_iter.next());
    }

    /// `iter.rs::count`
    #[test]
    fn iter_count(values in btree_set(any::<u32>(), ..=10_000), skip in 0..10_005usize) {
        let q = &mut Qme::start();
        let bitmap = q.build_sorted(&singletons(values.iter().copied())).expect("sorted");
        let iter = q.iter(bitmap);

        if let Some(n) = skip.checked_sub(1) {
            q.nth(iter, n);
        }
        let expected_count = values.len().saturating_sub(skip);
        let size_hint = q.size_hint(iter);
        prop_assert_eq!(expected_count, size_hint.0);
        prop_assert_eq!(Some(expected_count), size_hint.1);
        prop_assert_eq!(expected_count, q.drain(iter).len());
    }

    /// `iter.rs::rev_iter`
    #[test]
    fn iter_rev_iter(values in btree_set(any::<u32>(), ..=10_000)) {
        let q = &mut Qme::start();
        let bitmap = q.build_sorted(&singletons(values.iter().copied())).expect("sorted");
        let walk = q.iter(bitmap);
        prop_assert!(q.drain_back(walk).into_iter().eq(values.into_iter().rev()));
    }

    /// `iter.rs::interleaved_iter`
    #[test]
    fn iter_interleaved_iter(values in btree_set(any::<u32>(), 50_000..=100_000)) {
        let q = &mut Qme::start();
        let bitmap = q.build_sorted(&singletons(values.iter().copied())).expect("sorted");
        let walk = q.iter(bitmap);
        prop_assert!(q.drain_outside_in(walk) == outside_in(values));
    }
}

/// `values` taken alternately from the front and the back.
fn outside_in(values: impl IntoIterator<Item = u32>) -> Vec<u32> {
    let mut left: std::collections::VecDeque<u32> = values.into_iter().collect();
    let mut out = Vec::with_capacity(left.len());
    while let Some(front) = left.pop_front() {
        out.push(front);
        out.extend(left.pop_back());
    }
    out
}

/// `iter.rs::huge_nth`
#[test]
fn iter_huge_nth() {
    let q = &mut Qme::start();
    let bitmap = q.new_bm();
    let iter = q.iter(bitmap);
    assert_eq!(None, q.nth(iter, usize::MAX));
}

/// `iter.rs::rev_array`
#[test]
fn iter_rev_array() {
    let q = &mut Qme::start();
    let bitmap = q.collect(&[0..100]);
    let walk = q.iter(bitmap);
    assert!((0..100).rev().eq(q.drain_back(walk)));
}

/// `iter.rs::rev_bitmap`
#[test]
fn iter_rev_bitmap() {
    let q = &mut Qme::start();
    let bitmap = q.collect(&[0..100_001]);
    let walk = q.iter(bitmap);
    assert!((0..=100_000).rev().eq(q.drain_back(walk)));
}

/// `iter.rs::interleaved_array`
#[test]
fn iter_interleaved_array() {
    let q = &mut Qme::start();
    let bitmap = q.collect(&[0..100]);
    let walk = q.iter(bitmap);
    assert_eq!(outside_in(0..100), q.drain_outside_in(walk));
}

/// `iter.rs::interleaved_bitmap`
#[test]
fn iter_interleaved_bitmap() {
    let q = &mut Qme::start();
    let bitmap = q.collect(&[0..4098]);
    let walk = q.iter(bitmap);
    assert!(outside_in(0..=4097) == q.drain_outside_in(walk));
}

/// `iter.rs::run_nth_max`
#[test]
fn iter_run_nth_max() {
    let q = &mut Qme::start();
    let bitmap = q.new_bm();
    q.insert_range(bitmap, 0..0x1_0000);
    let iter = q.iter(bitmap);
    assert_eq!(q.nth(iter, 0x0_FFFF), Some(0x0_FFFF));
    assert_eq!(q.ilen(iter), 0);
    assert_eq!(q.nth(iter, 0), None);
    assert_eq!(q.next(iter), None);
}

/// `iter.rs::run_nth_back_max`
#[test]
fn iter_run_nth_back_max() {
    let q = &mut Qme::start();
    let bitmap = q.new_bm();
    q.insert_range(bitmap, 0..0x1_0000);
    let iter = q.iter(bitmap);
    assert_eq!(q.nth_back(iter, 0x0_FFFF), Some(0));
    assert_eq!(q.ilen(iter), 0);
    assert_eq!(q.nth_back(iter, 0), None);
    assert_eq!(q.next_back(iter), None);
}

// ============================================================================
// ops.rs
// (Upstream repeats each operator over owned / borrowed operands; QME has one function.)
// ============================================================================

/// `ops.rs::dense_equality_checks_contents`
#[test]
fn ops_dense_equality_checks_contents() {
    let q = &mut Qme::start();
    for pattern in [0x01u8, 0x55, 0x7f] {
        let bytes = std::vec![pattern; 3 * 8192];
        let args: String = bytes.iter().map(|b| format!(" {b}")).collect();
        let bitmap = q.make("lsb0", &format!(" 0{args}"));
        q.assert_matches(bitmap, &RoaringBitmap::from_lsb0_bytes(0, &bytes));
        assert_eq!(q.stats(bitmap, 1).0, 3);
        let copy = q.clone_bm(bitmap);
        q.assert_eq_bm(bitmap, copy);

        for offset in [0, 64, 65536 - 8, 65536, 3 * 65536 - 8] {
            let changed = q.clone_bm(bitmap);
            assert!(q.remove(changed, offset));
            q.assert_ne_bm(bitmap, changed);
            assert!(q.insert(changed, offset + 7));
            assert_eq!(q.len(bitmap), q.len(changed));
            q.assert_ne_bm(bitmap, changed);
            q.assert_ne_bm(changed, bitmap);

            assert!(q.remove(changed, offset + 7));
            assert!(q.insert(changed, offset));
            q.assert_eq_bm(bitmap, changed);
        }
    }
}

/// `ops.rs::equality_across_container_representations`
#[test]
fn ops_equality_across_container_representations() {
    let q = &mut Qme::start();
    for count in [1000, 10000] {
        let bitmap = q.collect(&[0..u64::from(count)]);
        if count < 4096 {
            assert_eq!(q.stats(bitmap, 0).0, 1);
        } else {
            assert_eq!(q.stats(bitmap, 1).0, 1);
        }
        let runs = q.clone_bm(bitmap);
        assert!(q.optimize(runs));
        assert_eq!(q.stats(runs, 2).0, 1);
        q.assert_eq_bm(bitmap, runs);
        q.assert_eq_bm(runs, bitmap);

        assert!(q.remove(runs, 0));
        assert!(q.insert(runs, count));
        assert_eq!(q.len(bitmap), q.len(runs));
        q.assert_ne_bm(bitmap, runs);
        q.assert_ne_bm(runs, bitmap);
    }
}

/// `ops.rs::or`
#[test]
fn ops_or() {
    let q = &mut Qme::start();
    let rb1 = q.collect(&[1..4]);
    let rb2 = q.collect(&[3..6]);
    let rb3 = q.collect(&[1..6]);

    let out = q.op("or", rb1, rb2);
    q.assert_eq_bm(rb3, out);
    assert_eq!(i128::from(q.len(rb3)), q.op_lens(rb1, rb2)[1]);

    let once = q.op("or", rb1, rb2);
    let twice = q.op("or", once, rb2);
    q.assert_eq_bm(rb3, twice);
}

/// `ops.rs::and`
#[test]
fn ops_and() {
    let q = &mut Qme::start();
    let rb1 = q.collect(&[1..4]);
    let rb2 = q.collect(&[3..6]);
    let rb3 = q.collect(&[3..4]);

    let out = q.op("and", rb1, rb2);
    q.assert_eq_bm(rb3, out);
    assert_eq!(i128::from(q.len(rb3)), q.op_lens(rb1, rb2)[0]);

    let once = q.op("and", rb1, rb2);
    let twice = q.op("and", once, rb2);
    q.assert_eq_bm(rb3, twice);
}

/// `ops.rs::sub`
#[test]
fn ops_sub() {
    let q = &mut Qme::start();
    let rb1 = q.collect(&[1..4000]);
    let rb2 = q.collect(&[3..5000]);
    let rb3 = q.collect(&[1..3]);

    let out = q.op("sub", rb1, rb2);
    q.assert_eq_bm(rb3, out);
    assert_eq!(i128::from(q.len(rb3)), q.op_lens(rb1, rb2)[2]);

    let once = q.op("sub", rb1, rb2);
    let twice = q.op("sub", once, rb2);
    q.assert_eq_bm(rb3, twice);
}

/// `ops.rs::subtraction_preserves_zero_element`
#[test]
fn ops_subtraction_preserves_zero_element() {
    let q = &mut Qme::start();
    let a = q.collect(&singletons([0, 35, 80, 104, 138, 214, 235, 258]));
    let b = q.collect(&singletons([9, 35, 42, 51, 111, 134, 231, 239]));

    let a = q.op("sub", a, b);

    assert!(
        q.contains(a, 0),
        "Element 0 should be present after subtraction"
    );
    let walk = q.iter(a);
    assert_eq!(q.drain(walk), [0, 80, 104, 138, 214, 235, 258]);
}

/// `ops.rs::xor`
#[test]
fn ops_xor() {
    let q = &mut Qme::start();
    let rb1 = q.collect(&[1..4]);
    let rb2 = q.collect(&[3..6]);
    let rb3 = q.collect(&[1..3, 4..6]);
    let rb4 = q.new_bm();

    let out = q.op("xor", rb1, rb2);
    q.assert_eq_bm(rb3, out);
    assert_eq!(i128::from(q.len(rb3)), q.op_lens(rb1, rb2)[3]);

    let again = q.op("xor", out, rb3);
    q.assert_eq_bm(rb4, again);
}

// ============================================================================
// serialization.rs
// ============================================================================

const BITMAP_WITHOUT_RUNS: &[u8] = include_bytes!("upstream/roaring/bitmapwithoutruns.bin");
const BITMAP_WITH_RUNS: &[u8] = include_bytes!("upstream/roaring/bitmapwithruns.bin");

fn test_data_values() -> Vec<Range<u64>> {
    let mut values = singletons((0..100).map(|i| i * 1000));
    values.extend(singletons((100_000..200_000).map(|i| i * 3)));
    values.push(700_000..800_000);
    values
}

#[track_caller]
fn serialize_and_deserialize(q: &mut Qme, bitmap: Bm) -> Bm {
    let buffer = q.serialize(bitmap);
    assert_eq!(buffer.len(), q.serialized_size(bitmap));
    q.deserialize(&buffer).expect("deserialize")
}

#[track_caller]
fn check_round_trip(ranges: &[Range<u64>]) {
    let q = &mut Qme::start();
    let original = q.collect(ranges);
    let new = serialize_and_deserialize(q, original);
    q.assert_eq_bm(original, new);
    q.assert_matches(new, &rr(ranges));
    // Differential: identical bytes to upstream's encoder.
    let mut expected = std::vec::Vec::new();
    rr(ranges).serialize_into(&mut expected).expect("serialize");
    assert!(q.serialize(original) == expected, "bytes differ");
}

/// `serialization.rs::test_deserialize_without_runs_from_provided_data`
#[test]
fn serialization_deserialize_without_runs() {
    let q = &mut Qme::start();
    let bitmap = q.deserialize(BITMAP_WITHOUT_RUNS).expect("deserialize");
    let expected = q.collect(&test_data_values());
    q.assert_eq_bm(bitmap, expected);
    q.assert_matches(bitmap, &rr(&test_data_values()));
}

/// `serialization.rs::test_deserialize_with_runs_from_provided_data`
#[test]
fn serialization_deserialize_with_runs() {
    let q = &mut Qme::start();
    let expected = q.collect(&test_data_values());
    q.optimize(expected);
    let bitmap = q.deserialize(BITMAP_WITH_RUNS).expect("deserialize");
    q.assert_eq_bm(bitmap, expected);
    q.assert_matches(bitmap, &rr(&test_data_values()));
}

/// `serialization.rs::test_serialize_into_provided_data`
#[test]
fn serialization_serialize_into_provided_data() {
    let q = &mut Qme::start();
    let bitmap = q.collect(&test_data_values());
    assert!(q.serialize(bitmap) == BITMAP_WITHOUT_RUNS);
}

/// `serialization.rs::test_serialize_with_runs_into_provided_data`
#[test]
fn serialization_serialize_with_runs_into_provided_data() {
    let q = &mut Qme::start();
    let bitmap = q.collect(&test_data_values());
    q.optimize(bitmap);
    assert!(q.serialize(bitmap) == BITMAP_WITH_RUNS);
}

/// `serialization.rs::test_empty`
#[test]
fn serialization_empty() {
    check_round_trip(&[]);
}

/// `serialization.rs::test_one`
#[test]
fn serialization_one() {
    let one = 1..2;
    check_round_trip(std::slice::from_ref(&one));
}

/// `serialization.rs::test_array`
#[test]
fn serialization_array() {
    check_round_trip(&[1000..3000]);
}

/// `serialization.rs::test_array_boundary`
#[test]
fn serialization_array_boundary() {
    check_round_trip(&[1000..5096]);
}

/// `serialization.rs::test_bitmap_boundary`
#[test]
fn serialization_bitmap_boundary() {
    check_round_trip(&[1000..5097]);
}

/// `serialization.rs::test_bitmap_high16bits`
#[test]
fn serialization_bitmap_high16bits() {
    let q = &mut Qme::start();
    let bitmap = q.new_bm();
    for i in 0..1u32 << 16 {
        q.insert(bitmap, i << 16);
    }
    let buffer = q.serialize(bitmap);
    let new = q.deserialize(&buffer);
    assert!(new.is_some());
    q.assert_eq_bm(bitmap, new.expect("deserialize"));
    let reference: RoaringBitmap = (0..1u32 << 16).map(|i| i << 16).collect();
    q.assert_matches(bitmap, &reference);
}

/// `serialization.rs::test_bitmap`
#[test]
fn serialization_bitmap() {
    check_round_trip(&[1000..6000]);
}

/// `serialization.rs::test_arrays`
#[test]
fn serialization_arrays() {
    check_round_trip(&[1000..3000, 70000..74000]);
}

/// `serialization.rs::test_bitmaps`
#[test]
fn serialization_bitmaps() {
    check_round_trip(&[1000..6000, 70000..77000]);
}

/// `serialization.rs::test_mixed`
#[test]
fn serialization_mixed() {
    check_round_trip(&[1000..3000, 70000..77000]);
}

/// `serialization.rs::test_strange`
#[test]
fn serialization_strange() {
    let values: Vec<u32> = include_str!("upstream/roaring/test_strange.txt")
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(|s| s.parse().expect("u32"))
        .collect();
    check_round_trip(&singletons(values));
}

/// `serialization.rs::test_runs`
#[test]
fn serialization_runs() {
    let q = &mut Qme::start();
    let original = q.collect(&[1000..3000, 70000..77000]);
    q.optimize(original);
    let new = serialize_and_deserialize(q, original);
    assert_eq!(q.len(original), q.len(new));
    assert_eq!(q.min(original), q.min(new));
    assert_eq!(q.max(original), q.max(new));
}

#[track_caller]
fn assert_invalid_serialization(serialized: &[u8], msg: &str) {
    let q = &mut Qme::start();
    assert!(q.deserialize(serialized).is_none(), "Expected error: {msg}");
}

/// `serialization.rs::deserialize_negative_container_count`
#[test]
fn serialization_negative_container_count() {
    let data = [0x3A, 0x30, 0, 0, 0x00, 0x00, 0x00, 0x80];
    assert_invalid_serialization(&data, "Negative container count");
}

/// `serialization.rs::deserialize_huge_container_count`
#[test]
fn serialization_huge_container_count() {
    const MAX_CONTAINERS: usize = 0xFFFF;
    let data = [0x3A, 0x30, 0, 0, 0x01, 0x00, 0x01, 0x00];
    assert_invalid_serialization(&data, "Huge container count");

    let full_size = data.len() + (MAX_CONTAINERS + 1) * (4 + 3 * 2);
    let mut full_data = std::vec![0; full_size];
    full_data[..data.len()].copy_from_slice(&data);
    assert_invalid_serialization(&full_data, "Huge container count");
}

/// `serialization.rs::deserialize_empty_run_container`
#[test]
fn serialization_empty_run_container() {
    let data = [0x3B, 0x30, 0x00, 0x00, 0x01, 0, 0, 0, 0, 0, 0];
    assert_invalid_serialization(&data, "Empty run container");
}

/// `serialization.rs::deserialize_run_container_contiguous_ranges`
#[test]
fn serialization_run_container_contiguous_ranges() {
    let data = [
        0x3B, 0x30, 0x00, 0x00, 0x01, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    ];
    assert_invalid_serialization(&data, "Contiguous ranges in run container");
}

/// `serialization.rs::deserialize_run_container_overlap`
#[test]
fn serialization_run_container_overlap() {
    let data = [
        0x3B, 0x30, 0x00, 0x00, 0x01, 0, 0, 4, 0, 2, 0, 0, 0, 4, 0, 1, 0, 0, 0,
    ];
    assert_invalid_serialization(&data, "Overlapping ranges in run container");
}

/// `serialization.rs::deserialize_run_container_overflow`
#[test]
fn serialization_run_container_overflow() {
    let data = [
        0x3B, 0x30, 0x00, 0x00, 0x01, 0, 0, 4, 0, 1, 0, 0xFE, 0xFF, 4, 0,
    ];
    assert_invalid_serialization(&data, "Overflow in run container");
}

/// `serialization.rs::deserialize_duplicate_keys`
#[test]
fn serialization_duplicate_keys() {
    let data = [
        0x3B, 0x30, 0x01, 0x00, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    ];
    assert_invalid_serialization(&data, "Duplicate keys in containers");
}

/// `serialization.rs::deserialize_unsorted_keys`
#[test]
fn serialization_unsorted_keys() {
    let data = [0x3B, 0x30, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    assert_invalid_serialization(&data, "Unsorted keys in containers");
}

/// `serialization.rs::deserialize_array_duplicate_value`
#[test]
fn serialization_array_duplicate_value() {
    let data = [0x3B, 0x30, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0];
    assert_invalid_serialization(&data, "Duplicate values in array container");
}

/// `serialization.rs::deserialize_array_unsorted_values`
#[test]
fn serialization_array_unsorted_values() {
    let data = [0x3B, 0x30, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0];
    assert_invalid_serialization(&data, "Unsorted values in array container");
}

/// `serialization.rs::deserialize_bitset_incorrect_cardinality`
#[test]
fn serialization_bitset_incorrect_cardinality() {
    let data_start = [0x3B, 0x30, 0, 0, 0, 0, 0, 0xFF, 0xFF];
    let mut data = std::vec![0xFF; data_start.len() + (1 << 16) / 8];
    data[..data_start.len()].copy_from_slice(&data_start);
    let q = &mut Qme::start();
    let result = q.deserialize(&data).expect("valid bitset");
    assert_eq!(q.len(result), 0x1_0000);

    data[data_start.len()] = 0x0;
    assert_invalid_serialization(&data, "Bitset incorrect cardinality");
}

// ============================================================================
// iter_advance_to.rs
// (`into_iter` tests run the same QME iterator: QME has no owned / borrowed split.)
// ============================================================================

fn of(q: &mut Qme, values: &[u32]) -> Bm {
    q.collect(&singletons(values.iter().copied()))
}

const BASIC: [u32; 8] = [1, 2, 3, 4, 11, 12, 13, 14];
const MULTI: [u32; 5] = [1, 2, 3, 100000, 100001];

/// `iter_advance_to.rs::iter_basic`
#[test]
fn advance_iter_basic() {
    let q = &mut Qme::start();
    let bm = of(q, &BASIC);
    let i = q.iter(bm);
    q.advance_to(i, 10);
    for n in 11..=14 {
        assert_eq!(q.next(i), Some(n));
    }
    assert_eq!(q.next(i), None);
}

/// `iter_advance_to.rs::to_missing_container`
#[test]
fn advance_to_missing_container() {
    let q = &mut Qme::start();
    let bm = of(q, &[1, 0x2_0001, 0x2_0002]);
    let i = q.iter(bm);
    q.advance_to(i, 0x1_0000);
    assert_eq!(q.next(i), Some(0x2_0001));
    assert_eq!(q.next(i), Some(0x2_0002));
    assert_eq!(q.next(i), None);
}

/// `iter_advance_to.rs::iter_back_basic`
#[test]
fn advance_iter_back_basic() {
    let q = &mut Qme::start();
    let bm = of(q, &BASIC);
    let i = q.iter(bm);
    q.advance_back_to(i, 10);
    assert_eq!(q.next(i), Some(1));
    assert_eq!(q.next(i), Some(2));
    assert_eq!(q.next_back(i), Some(4));
    assert_eq!(q.next_back(i), Some(3));
    assert_eq!(q.next(i), None);
    assert_eq!(q.next_back(i), None);
}

/// `iter_advance_to.rs::iter_advance_past_end`
#[test]
fn advance_iter_advance_past_end() {
    let q = &mut Qme::start();
    let bm = of(q, &BASIC);
    let i = q.iter(bm);
    q.advance_to(i, 15);
    assert_eq!(q.size_hint(i), (0, Some(0)));
    assert_eq!(q.next(i), None);
}

/// `iter_advance_to.rs::iter_multi_container`
#[test]
fn advance_iter_multi_container() {
    let q = &mut Qme::start();
    let bm = of(q, &MULTI);
    let i = q.iter(bm);
    q.advance_to(i, 3);
    for (left, value) in [(3, 3), (2, 100000), (1, 100001)] {
        assert_eq!(q.size_hint(i), (left, Some(left)));
        assert_eq!(q.next(i), Some(value));
    }
    assert_eq!(q.size_hint(i), (0, Some(0)));
    assert_eq!(q.next(i), None);
    assert_eq!(q.size_hint(i), (0, Some(0)));
}

/// `iter_empty` / `into_iter_empty` and their `advance_back_to` counterparts.
#[track_caller]
fn check_empty_iter(back: bool) {
    let q = &mut Qme::start();
    let bm = q.new_bm();
    let i = q.iter(bm);
    if back {
        q.advance_back_to(i, 31337);
    } else {
        q.advance_to(i, 31337);
    }
    assert_eq!(q.size_hint(i), (0, Some(0)));
    assert_eq!(q.next(i), None);
}

/// `iter_advance_to.rs::iter_empty`, `into_iter_empty`
#[test]
fn advance_iter_empty() {
    check_empty_iter(false);
}

/// `iter_advance_to.rs::iter_back_empty`, `into_iter_back_empty`
#[test]
fn advance_iter_back_empty() {
    check_empty_iter(true);
}

/// `iter_advance_to.rs::into_iter_basic`
#[test]
fn advance_into_iter_basic() {
    let q = &mut Qme::start();
    let bm = of(q, &BASIC);
    let i = q.iter(bm);
    q.advance_to(i, 10);
    let mut expected_size_hint = 4;
    assert_eq!(
        q.size_hint(i),
        (expected_size_hint, Some(expected_size_hint))
    );
    for n in 11..=14 {
        assert_eq!(q.next(i), Some(n));
        expected_size_hint -= 1;
        assert_eq!(
            q.size_hint(i),
            (expected_size_hint, Some(expected_size_hint))
        );
    }
    assert_eq!(q.next(i), None);
}

/// `iter_advance_to.rs::into_iter_multi_container`
#[test]
fn advance_into_iter_multi_container() {
    let q = &mut Qme::start();
    let bm = of(q, &MULTI);
    let i = q.iter(bm);
    q.advance_to(i, 3);
    assert_eq!(q.size_hint(i), (3, Some(3)));
    assert_eq!(q.next(i), Some(3));
    assert_eq!(q.next(i), Some(100000));
    assert_eq!(q.next(i), Some(100001));
    assert_eq!(q.next(i), None);
}

/// `iter_advance_to.rs::advance_to_with_tail_iter`
#[test]
fn advance_to_with_tail_iter() {
    let q = &mut Qme::start();
    let bm = of(q, &MULTI);
    let i = q.iter(bm);
    q.next_back(i);
    q.advance_to(i, 100000);
    assert_eq!(q.size_hint(i), (1, Some(1)));
    assert_eq!(q.next(i), Some(100000));
    assert_eq!(q.size_hint(i), (0, Some(0)));
    assert_eq!(q.next(i), None);
}

/// `iter_advance_to.rs::advance_to_end`
#[test]
fn advance_to_end() {
    let q = &mut Qme::start();
    let bitmap = of(q, &[u32::MAX]);
    let iter = q.iter(bitmap);
    q.advance_to(iter, u32::MAX);
    assert_eq!(Some(u32::MAX), q.next(iter));
    assert_eq!(None, q.next(iter));
}

fn every_other(q: &mut Qme) -> Bm {
    q.collect(&singletons((0..=0x2_0000).step_by(2)))
}

/// `iter_advance_to.rs::advance_bitset`
#[test]
fn advance_bitset() {
    let q = &mut Qme::start();
    let bitmap = every_other(q);
    let iter = q.iter(bitmap);
    q.advance_to(iter, 0x1_0000 - 4);
    q.advance_back_to(iter, 0x1_0000 + 5);
    assert_eq!(q.next(iter), Some(0x1_0000 - 4));
    assert_eq!(q.next_back(iter), Some(0x1_0000 + 4));

    assert_eq!(q.next(iter), Some(0x1_0000 - 2));
    assert_eq!(q.next(iter), Some(0x1_0000));
    assert_eq!(q.next(iter), Some(0x1_0000 + 2));
    assert_eq!(q.next(iter), None);
    assert_eq!(q.next_back(iter), None);
}

/// `iter_advance_to.rs::advance_bitset_current_word`
#[test]
fn advance_bitset_current_word() {
    let q = &mut Qme::start();
    let bitmap = every_other(q);
    let iter = q.iter(bitmap);
    q.advance_to(iter, 4);
    q.advance_back_to(iter, 0x2_0000 - 4);
    for i in (4..=(0x2_0000 - 4)).step_by(2) {
        assert_eq!(q.next(iter), Some(i));
    }
    assert_eq!(q.next(iter), None);
}

/// `iter_advance_to.rs::advance_bitset_to_end_word`
#[test]
fn advance_bitset_to_end_word() {
    let q = &mut Qme::start();
    let bitmap = every_other(q);
    let iter = q.iter(bitmap);
    q.advance_to(iter, 0x1_0000 - 4);
    for i in ((0x1_0000 - 4)..=0x2_0000).step_by(2) {
        assert_eq!(q.next(iter), Some(i));
    }
    assert_eq!(q.next(iter), None);
}

/// `iter_advance_to.rs::advance_bitset_back_to_start_word`
#[test]
fn advance_bitset_back_to_start_word() {
    let q = &mut Qme::start();
    let bitmap = every_other(q);
    let iter = q.iter(bitmap);
    q.advance_back_to(iter, 0x1_0000 - 4);
    for i in (0..=(0x1_0000 - 4)).step_by(2) {
        assert_eq!(q.next(iter), Some(i));
    }
    assert_eq!(q.next(iter), None);
}

/// A bitmap filled by `insert_range`, and an iterator over it.
fn ranged(q: &mut Qme, range: impl RangeBounds<u32>) -> (Bm, It) {
    let bitmap = q.new_bm();
    q.insert_range(bitmap, range);
    let iter = q.iter(bitmap);
    (bitmap, iter)
}

/// `iter_advance_to.rs::advance_run_past_the_end`
#[test]
fn advance_run_past_the_end() {
    let q = &mut Qme::start();
    let (_, iter) = ranged(q, 0..=0x35B00);
    q.advance_to(iter, 0x35B01);
    assert_eq!(q.next(iter), None);
}

/// `iter_advance_to.rs::advance_run_back_before_start`
#[test]
fn advance_run_back_before_start() {
    let q = &mut Qme::start();
    let (_, iter) = ranged(q, 500..=0x35B00);
    q.advance_back_to(iter, 499);
    assert_eq!(q.next_back(iter), None);
}

/// `iter_advance_to.rs::advance_run_back_reduces_forward_iter`
#[test]
fn advance_run_back_reduces_forward_iter() {
    let q = &mut Qme::start();
    let (_, iter) = ranged(q, 0..=0x4000);
    q.advance_back_to(iter, 1);
    assert_eq!(q.next(iter), Some(0));
    assert_eq!(q.next(iter), Some(1));
    assert_eq!(q.next(iter), None);
}

/// `iter_advance_to.rs::advance_run_front_and_back_past_each_other`
#[test]
fn advance_run_front_and_back_past_each_other() {
    let q = &mut Qme::start();
    let (_, iter) = ranged(q, 0..=0x4000);
    q.advance_back_to(iter, 100);
    q.advance_to(iter, 300);
    assert_eq!(q.next(iter), None);
}

/// `iter_advance_to.rs::advance_run_both_sides_past_each_other`
#[test]
fn advance_run_both_sides_past_each_other() {
    let q = &mut Qme::start();
    let (_, iter) = ranged(q, 0..0x1000);
    q.advance_back_to(iter, 100);
    q.advance_to(iter, 0xFFFF);
    assert_eq!(q.ilen(iter), 0);
    assert_eq!(q.nth_back(iter, 0), None);
}

/// `iter_advance_to.rs::advance_run_with_nth`
#[test]
fn advance_run_with_nth() {
    let q = &mut Qme::start();
    let (_, iter) = ranged(q, 36141..=224407);
    q.advance_back_to(iter, 101779);
    assert_eq!(q.nth(iter, 100563), None);
}

/// `iter_advance_to.rs::advance_to_with_next_len`
#[test]
fn advance_to_with_next_len() {
    let q = &mut Qme::start();
    let (_, iter) = ranged(q, 100..0x4000);
    q.advance_back_to(iter, 100);
    assert_eq!(q.next(iter), Some(100));
    assert_eq!(q.ilen(iter), 0);
    assert_eq!(q.nth_back(iter, 0), None);
}

/// `iter_advance_to.rs::tmp`
#[test]
fn advance_tmp() {
    let q = &mut Qme::start();
    let (_, iter) = ranged(q, 196363..=262143);
    assert_eq!(q.next_back(iter), Some(262143));
    q.advance_to(iter, 228960);
    assert_eq!(q.nth(iter, 36643), None);
}

/// `iter_advance_to.rs::advance_bitset_front_and_back_past_each_other`
#[test]
fn advance_bitset_front_and_back_past_each_other() {
    let q = &mut Qme::start();
    let bitmap = q.new_bm();
    q.insert_range(bitmap, 0..=0x4000);
    q.remove_run_compression(bitmap);
    let iter = q.iter(bitmap);
    q.advance_back_to(iter, 100);
    q.advance_to(iter, 300);
    assert_eq!(q.next(iter), None);
}

/// `iter_advance_to.rs::combine_with_nth`
#[test]
fn advance_combine_with_nth() {
    let q = &mut Qme::start();
    let bitmap = q.new_bm();
    q.insert_range(bitmap, 0..=0xFFFF);
    q.remove_run_compression(bitmap);
    let iter = q.iter(bitmap);
    assert_eq!(q.nth(iter, 100), Some(100));
    q.advance_back_to(iter, 50);
    assert_eq!(q.next_back(iter), None);
}

// ============================================================================
// iter_next_many.rs
// ============================================================================

/// Repeats `next_many` until it returns nothing.
fn drain_many(q: &mut Qme, iter: It, cap: usize) -> Vec<u32> {
    let mut all = Vec::new();
    loop {
        let out = q.next_many(iter, cap);
        if out.is_empty() {
            return all;
        }
        all.extend(out);
    }
}

/// `iter_next_many.rs::next_many_simple`
#[test]
fn next_many_simple() {
    let q = &mut Qme::start();
    let bitmap = q.collect(&[0..100]);
    let iter = q.iter(bitmap);
    for expected in [0..32, 32..64, 64..96, 96..100] {
        assert_eq!(q.next_many(iter, 32), expected.collect::<Vec<_>>());
    }
    assert!(q.next_many(iter, 32).is_empty());
}

/// `iter_next_many.rs::next_many_into_iter`
#[test]
fn next_many_into_iter() {
    let q = &mut Qme::start();
    let bitmap = q.collect(&[0..100]);
    let iter = q.iter(bitmap);
    assert_eq!(drain_many(q, iter, 32), (0..100).collect::<Vec<_>>());
}

/// `iter_next_many.rs::next_many_empty_buffer`
#[test]
fn next_many_empty_buffer() {
    let q = &mut Qme::start();
    let bitmap = q.collect(&[0..10]);
    let iter = q.iter(bitmap);
    assert!(q.next_many(iter, 0).is_empty());
    assert_eq!(q.next(iter), Some(0));
}

/// `iter_next_many.rs::next_many_empty_bitmap`
#[test]
fn next_many_empty_bitmap() {
    let q = &mut Qme::start();
    let bitmap = q.new_bm();
    let iter = q.iter(bitmap);
    assert!(q.next_many(iter, 32).is_empty());
}

/// `iter_next_many.rs::next_many_multiple_containers`
#[test]
fn next_many_multiple_containers() {
    let q = &mut Qme::start();
    let bitmap = q.collect(&[65530..65545]);
    let iter = q.iter(bitmap);
    assert_eq!(q.next_many(iter, 32), (65530..65545).collect::<Vec<_>>());
}

/// `iter_next_many.rs::next_many_large_buffer`
#[test]
fn next_many_large_buffer() {
    let q = &mut Qme::start();
    let bitmap = q.collect(&[0..50]);
    let iter = q.iter(bitmap);
    assert_eq!(q.next_many(iter, 1000), (0..50).collect::<Vec<_>>());
}

/// `iter_next_many.rs::next_many_bitmap_store`
#[test]
fn next_many_bitmap_store() {
    let q = &mut Qme::start();
    let bitmap = q.collect(&[0..10000]);
    let iter = q.iter(bitmap);
    assert_eq!(drain_many(q, iter, 512), (0..10000).collect::<Vec<_>>());
}

/// `iter_next_many.rs::next_many_run_store`
#[test]
fn next_many_run_store() {
    let q = &mut Qme::start();
    let bitmap = q.new_bm();
    q.insert_range(bitmap, 0..1000);
    q.insert_range(bitmap, 2000..3000);
    let iter = q.iter(bitmap);
    let expected: Vec<u32> = (0..1000).chain(2000..3000).collect();
    assert_eq!(drain_many(q, iter, 256), expected);
}

/// `iter_next_many.rs::next_many_interleaved_with_next`
#[test]
fn next_many_interleaved_with_next() {
    let q = &mut Qme::start();
    let bitmap = q.collect(&[0..100]);
    let iter = q.iter(bitmap);
    assert_eq!(q.next_many(iter, 10), (0..10).collect::<Vec<_>>());
    assert_eq!(q.next(iter), Some(10));
    assert_eq!(q.next_many(iter, 10), (11..21).collect::<Vec<_>>());
    assert_eq!(q.next(iter), Some(21));
}

fn check_next_many(values: std::collections::BTreeSet<u32>, cap: usize) {
    let q = &mut Qme::start();
    let bitmap = q
        .build_sorted(&singletons(values.iter().copied()))
        .expect("sorted");
    let iter = q.iter(bitmap);
    assert!(drain_many(q, iter, cap).into_iter().eq(values));
}

proptest! {
    /// `iter_next_many.rs::next_many_correctness` and `next_many_into_iter_correctness`
    #[test]
    fn next_many_correctness(values in btree_set(any::<u32>(), ..=10_000)) {
        check_next_many(values, 128);
    }

    /// `iter_next_many.rs::next_many_various_buffer_sizes`
    #[test]
    fn next_many_various_buffer_sizes(
        values in btree_set(any::<u32>(), 100..=1000),
        buf_size in 1usize..=500
    ) {
        check_next_many(values, buf_size);
    }
}

// ============================================================================
// iter_next_range.rs
// ============================================================================

/// One iterator step and the value upstream expects from it.
enum Step {
    Next(Option<u32>),
    Back(Option<u32>),
    Range(Option<(u32, u32)>),
    RangeBack(Option<(u32, u32)>),
    Advance(u32),
    AdvanceBack(u32),
}
use Step::{Advance, AdvanceBack, Back, Next, Range as Run, RangeBack};

#[track_caller]
fn run_steps(q: &mut Qme, bitmap: Bm, steps: &[Step]) {
    let iter = q.iter(bitmap);
    let ends = |r: Option<std::ops::RangeInclusive<u32>>| r.map(|r| (*r.start(), *r.end()));
    for (at, step) in steps.iter().enumerate() {
        match *step {
            Next(want) => assert_eq!(q.next(iter), want, "step {at}: next"),
            Back(want) => assert_eq!(q.next_back(iter), want, "step {at}: next_back"),
            Run(want) => assert_eq!(ends(q.next_range(iter)), want, "step {at}: next_range"),
            RangeBack(want) => assert_eq!(
                ends(q.next_range_back(iter)),
                want,
                "step {at}: next_range_back"
            ),
            Advance(v) => q.advance_to(iter, v),
            AdvanceBack(v) => q.advance_back_to(iter, v),
        }
    }
}

#[track_caller]
fn check_steps(values: &[u32], steps: &[Step]) {
    let q = &mut Qme::start();
    let bitmap = of(q, values);
    run_steps(q, bitmap, steps);
}

/// `iter_next_range.rs::next_range_basic`, `into_iter_next_range_basic`
#[test]
fn next_range_basic() {
    check_steps(
        &[1, 2, 4, 5],
        &[
            Run(Some((1, 2))),
            Next(Some(4)),
            Run(Some((5, 5))),
            Next(None),
            Run(None),
        ],
    );
}

/// `iter_next_range.rs::next_range_back_basic`, `into_iter_next_range_back_basic`
#[test]
fn next_range_back_basic() {
    check_steps(
        &[1, 2, 4, 5],
        &[
            RangeBack(Some((4, 5))),
            Back(Some(2)),
            RangeBack(Some((1, 1))),
            Back(None),
            RangeBack(None),
        ],
    );
}

/// `iter_next_range.rs::next_range_single_elements`
#[test]
fn next_range_single_elements() {
    check_steps(
        &[1, 3, 5, 7],
        &[
            Run(Some((1, 1))),
            Next(Some(3)),
            Run(Some((5, 5))),
            Next(Some(7)),
            Run(None),
            Next(None),
        ],
    );
}

/// `iter_next_range.rs::next_range_long_consecutive`
#[test]
fn next_range_long_consecutive() {
    check_steps(
        &[1, 2, 3, 4, 5, 6, 7, 8, 9, 10],
        &[Run(Some((1, 10))), Next(None), Run(None)],
    );
}

/// `iter_next_range.rs::next_range_partial_consumption`
#[test]
fn next_range_partial_consumption() {
    check_steps(
        &[1, 2, 3, 4, 5, 10, 11, 12],
        &[
            Next(Some(1)),
            Next(Some(2)),
            Run(Some((3, 5))),
            Next(Some(10)),
            Run(Some((11, 12))),
        ],
    );
}

/// `iter_next_range.rs::next_range_back_partial_consumption`
#[test]
fn next_range_back_partial_consumption() {
    check_steps(
        &[1, 2, 3, 10, 11, 12],
        &[
            Back(Some(12)),
            Back(Some(11)),
            RangeBack(Some((10, 10))),
            Back(Some(3)),
            RangeBack(Some((1, 2))),
        ],
    );
}

/// `iter_next_range.rs::next_range_empty_bitmap`
#[test]
fn next_range_empty_bitmap() {
    check_steps(&[], &[Run(None), RangeBack(None)]);
}

/// `iter_next_range.rs::next_range_single_element_bitmap`
#[test]
fn next_range_single_element_bitmap() {
    check_steps(&[42], &[Run(Some((42, 42))), Next(None)]);
    check_steps(&[42], &[RangeBack(Some((42, 42))), Back(None)]);
}

/// `iter_next_range.rs::next_range_mixed_operations`
#[test]
fn next_range_mixed_operations() {
    check_steps(
        &[1, 2, 3, 10, 11, 12, 20],
        &[
            Next(Some(1)),
            Back(Some(20)),
            Run(Some((2, 3))),
            RangeBack(Some((10, 12))),
            Next(None),
            Back(None),
        ],
    );
}

/// `iter_next_range.rs::next_range_multi_container`
#[test]
fn next_range_multi_container() {
    check_steps(
        &[1, 2, 0x1_0000, 0x1_0001, 0x1_0002],
        &[
            Run(Some((1, 2))),
            Next(Some(0x1_0000)),
            Run(Some((0x1_0001, 0x1_0002))),
            Next(None),
        ],
    );
}

/// `iter_next_range.rs::next_range_u32_max_boundary`
#[test]
fn next_range_u32_max_boundary() {
    check_steps(
        &[u32::MAX - 2, u32::MAX - 1, u32::MAX],
        &[Run(Some((u32::MAX - 2, u32::MAX))), Next(None)],
    );
}

/// `iter_next_range.rs::next_range_advance_to_integration`
#[test]
fn next_range_advance_to_integration() {
    check_steps(
        &[1, 2, 3, 4, 5, 10, 11, 12, 13],
        &[
            Advance(3),
            Run(Some((3, 5))),
            Next(Some(10)),
            Run(Some((11, 13))),
        ],
    );
}

/// `iter_next_range.rs::next_range_advance_back_to_integration`
#[test]
fn next_range_advance_back_to_integration() {
    check_steps(
        &[1, 2, 3, 4, 5, 10, 11, 12, 13],
        &[
            AdvanceBack(12),
            RangeBack(Some((10, 12))),
            Back(Some(5)),
            RangeBack(Some((1, 4))),
        ],
    );
}

/// `iter_next_range.rs::next_range_exhausted_iterator`
#[test]
fn next_range_exhausted_iterator() {
    check_steps(
        &[1, 2, 3],
        &[
            Next(Some(1)),
            Next(Some(2)),
            Next(Some(3)),
            Run(None),
            RangeBack(None),
        ],
    );
}

/// `iter_next_range.rs::next_range_overlapping_calls`
#[test]
fn next_range_overlapping_calls() {
    check_steps(
        &[1, 2, 3, 10, 11],
        &[Run(Some((1, 3))), Run(Some((10, 11))), Run(None)],
    );
}

/// `iter_next_range.rs::next_range_very_sparse`
#[test]
fn next_range_very_sparse() {
    check_steps(
        &[0, 1000, 2000, 3000],
        &[
            Run(Some((0, 0))),
            Next(Some(1000)),
            Run(Some((2000, 2000))),
            Next(Some(3000)),
            Run(None),
        ],
    );
}

/// `iter_next_range.rs::next_range_dense_bitmap`
#[test]
fn next_range_dense_bitmap() {
    let q = &mut Qme::start();
    let bm = q.new_bm();
    for i in (0..100).chain(200..300).chain(500..600) {
        q.insert(bm, i);
    }
    run_steps(
        q,
        bm,
        &[
            Run(Some((0, 99))),
            Next(Some(200)),
            Run(Some((201, 299))),
            Next(Some(500)),
            Run(Some((501, 599))),
            Next(None),
        ],
    );
}

/// `iter_next_range.rs::next_range_multi_container_range`
#[test]
fn next_range_multi_container_range() {
    let q = &mut Qme::start();
    let (bm, _) = ranged(q, 0..=0x4_0000);
    run_steps(
        q,
        bm,
        &[
            Next(Some(0)),
            Next(Some(1)),
            Run(Some((2, 0x4_0000))),
            Run(None),
            Next(None),
        ],
    );
}

/// Upstream's `_bitmap_store` tests: insert each value, `remove_run_compression`, then step.
#[track_caller]
fn check_store_steps(values: impl IntoIterator<Item = u32>, steps: &[Step]) {
    let q = &mut Qme::start();
    let bm = q.new_bm();
    for v in values {
        q.insert(bm, v);
    }
    q.remove_run_compression(bm);
    run_steps(q, bm, steps);
}

fn pairs_every(range: Range<u32>, step: usize) -> impl Iterator<Item = u32> {
    range.step_by(step).flat_map(|i| [i, i + 1])
}

/// `iter_next_range.rs::next_range_bitmap_store_forced`
#[test]
fn next_range_bitmap_store_forced() {
    check_store_steps(
        pairs_every(0..20000, 4),
        &[Run(Some((0, 1))), Next(Some(4)), Run(Some((5, 5)))],
    );
}

/// `iter_next_range.rs::next_range_back_bitmap_store_forced`
#[test]
fn next_range_back_bitmap_store_forced() {
    check_store_steps(pairs_every(0..20000, 4), &[RangeBack(Some((19996, 19997)))]);
}

/// `iter_next_range.rs::next_range_bitmap_store_dense_with_gaps`
#[test]
fn next_range_bitmap_store_dense_with_gaps() {
    check_store_steps(
        (0..10000).filter(|i| i % 3 != 0),
        &[Run(Some((1, 2))), Next(Some(4)), Run(Some((5, 5)))],
    );
}

/// `iter_next_range.rs::next_range_bitmap_store_partial_consumption`
#[test]
fn next_range_bitmap_store_partial_consumption() {
    check_store_steps(
        pairs_every(1000..8000, 3),
        &[Next(Some(1000)), Next(Some(1001)), Run(Some((1003, 1004)))],
    );
}

/// `iter_next_range.rs::next_range_bitmap_store_mixed_operations`
#[test]
fn next_range_bitmap_store_mixed_operations() {
    // `last_element` is `bm.iter().next_back()`: the last pair is (9999, 10000).
    check_store_steps(
        pairs_every(0..10000, 3),
        &[
            Next(Some(0)),
            Back(Some(10000)),
            Run(Some((1, 1))),
            Next(Some(3)),
            Run(Some((4, 4))),
        ],
    );
}

/// `iter_next_range.rs::next_range_bitmap_store_single_elements`
#[test]
fn next_range_bitmap_store_single_elements() {
    check_store_steps(
        (0..20000).step_by(5),
        &[
            Run(Some((0, 0))),
            Next(Some(5)),
            Run(Some((10, 10))),
            Next(Some(15)),
            Run(Some((20, 20))),
        ],
    );
}

/// `iter_next_range.rs::next_range_bitmap_store_alternating_pattern`
#[test]
fn next_range_bitmap_store_alternating_pattern() {
    check_store_steps(
        (0..10000).step_by(2),
        &[
            Run(Some((0, 0))),
            Next(Some(2)),
            Run(Some((4, 4))),
            Next(Some(6)),
            Run(Some((8, 8))),
        ],
    );
}

/// `iter_next_range.rs::next_range_bitmap_store_with_small_clusters`
#[test]
fn next_range_bitmap_store_with_small_clusters() {
    check_store_steps(
        (0..15000).step_by(8).flat_map(|b| [b, b + 1, b + 2]),
        &[
            Run(Some((0, 2))),
            Next(Some(8)),
            Run(Some((9, 10))),
            Next(Some(16)),
            Run(Some((17, 18))),
        ],
    );
}

/// `iter_next_range.rs::range_partial_consume`
#[test]
fn next_range_range_partial_consume() {
    let q = &mut Qme::start();
    let (bm, _) = ranged(q, 0..=0x3FFF);
    run_steps(q, bm, &[Next(Some(0)), RangeBack(Some((1, 0x3FFF)))]);
}

/// `iter_next_range.rs::range_with_initial_next`
#[test]
fn next_range_range_with_initial_next() {
    let q = &mut Qme::start();
    let (bm, _) = ranged(q, 69311..=180090);
    run_steps(
        q,
        bm,
        &[Next(Some(69311)), RangeBack(Some((69312, 180090)))],
    );
}

/// `iter_next_range.rs::range_with_gap`
#[test]
fn next_range_range_with_gap() {
    let q = &mut Qme::start();
    let (bm, _) = ranged(q, 0x2_0000..=0x2_FFFF);
    q.remove(bm, 0x2_1000);
    q.remove_run_compression(bm);
    run_steps(
        q,
        bm,
        &[Run(Some((0x2_0000, 0x2_0FFF))), Next(Some(0x2_1001))],
    );
}

/// `iter_next_range.rs::range_back_after_next`
#[test]
fn next_range_range_back_after_next() {
    let q = &mut Qme::start();
    let (bm, _) = ranged(q, 0..=0x3_FFFF);
    q.remove(bm, 0x0_3000);
    run_steps(
        q,
        bm,
        &[Next(Some(0)), RangeBack(Some((0x0_3001, 0x3_FFFF)))],
    );
}

// ============================================================================
// iter_range.rs
// ============================================================================

/// `iter_range.rs::range_array`
#[test]
fn iter_range_range_array() {
    let q = &mut Qme::start();
    let rb = q.new_bm();
    for v in [0, 1, 10, 100_000, 999_999, 1_000_000] {
        q.insert(rb, v);
    }
    let it = q.range(rb, 1..=999_999).expect("valid range");
    assert_eq!(q.drain(it), [1, 10, 100_000, 999_999]);
}

/// `iter_range.rs::range_bitmap`
#[test]
fn iter_range_range_bitmap() {
    let q = &mut Qme::start();
    let rb = q.build_sorted(&[10..5000]).expect("sorted");
    let it = q.range(rb, 0..13).expect("valid range");
    assert_eq!(q.drain(it), [10, 11, 12]);
}

/// `iter_range.rs::empty_range`
#[test]
fn iter_range_empty_range() {
    use Bound::{Excluded, Included, Unbounded};
    let q = &mut Qme::start();
    let rb = q.build_sorted(&[10..5000]).expect("sorted");
    for bounds in [
        (Included(0), Excluded(0)),
        (Unbounded, Excluded(0)),
        (Included(13), Excluded(13)),
        (Excluded(1), Included(1)),
        (Included(u32::MAX), Excluded(u32::MAX)),
        (Excluded(u32::MAX), Included(u32::MAX)),
        (Excluded(u32::MAX), Unbounded),
    ] {
        let it = q.range(rb, bounds).expect("valid range");
        assert_eq!(q.next(it), None, "{bounds:?}");
    }
}

/// `iter_range.rs::invalid_range`, `into_invalid_range` (upstream panics with this message)
#[test]
fn iter_range_invalid_range() {
    let q = &mut Qme::start();
    let rb = q.build_sorted(&[10..5000]).expect("sorted");
    #[allow(clippy::reversed_empty_ranges)]
    let result = q.range(rb, 13..0);
    assert_eq!(result.err(), Some("range start is greater than range end"));
}

/// `iter_range.rs::invalid_range_equal_excluded`, `into_invalid_range_equal_excluded`
#[test]
fn iter_range_invalid_range_equal_excluded() {
    let q = &mut Qme::start();
    let rb = q.build_sorted(&[10..5000]).expect("sorted");
    let result = q.range(rb, (Bound::Excluded(13), Bound::Excluded(13)));
    assert_eq!(
        result.err(),
        Some("range start and end are equal and excluded")
    );
}

proptest! {
    /// `iter_range.rs::proptest_range`
    #[test]
    fn iter_range_proptest_range(
        values in btree_set(..=262_143_u32, ..=1000),
        range_a in 0u32..262_143,
        range_b in 0u32..262_143,
    ) {
        let q = &mut Qme::start();
        let range = range_a.min(range_b)..=range_a.max(range_b);

        let bitmap = q.build_sorted(&singletons(values.iter().copied())).expect("sorted");
        let expected: Vec<u32> = values.range(range.clone()).copied().collect();
        let it = q.range(bitmap, range).expect("valid range");

        prop_assert_eq!(expected, q.drain(it));
    }
}

// ============================================================================
// Not upstream: the built-in evaluator agrees with the compiled code on the new layer
// ============================================================================

#[test]
fn evaluator_agrees_on_multi_container_operations() {
    let src = example_source()
        + r#"
fn evaluator_probe() -> (Int, Int, Int, Int, Int, Int, Bool) {
  let (a_added, a) = rb_insert_range(rb_new(), 65530, 65600);
  let (added, b) = rb_insert(rb_new(), 7);
  let (b_added, b2) = rb_insert_range(b, 65590, 131080);
  let both: unique RoaringBitmap = rb_and(a, b2);
  let either: unique RoaringBitmap = rb_or(a, b2);
  let (found, third) = rb_select(either, 2);
  let (n_bytes, bytes) = rb_serialize(either);
  let (ok, back) = rb_deserialize(n_bytes, bytes);
  return (a_added, rb_len(both), rb_len(either), rb_rank(either, 65536), third, n_bytes,
    ok && rb_eq(back, either));
}
"#;
    let report = check_source(&src);
    assert!(report.is_ok(), "{:?}", report.diagnostics);
    let (orig, _) = build_fn_tables(&parse_program(&src).expect("parse"));
    let got = eval_zero_arg_in_program(&orig["evaluator_probe"], &orig).expect("evaluate");

    let a = rr(&[65530..65601]);
    let b = rr(&[7..8, 65590..131_081]);
    let union = &a | &b;
    let int = |v: u64| EvalValue::Int(i128::from(v));
    let EvalValue::Tuple(fields) = got else {
        panic!("expected a tuple")
    };
    assert_eq!(fields[0], int(a.len()));
    assert_eq!(fields[1], int((&a & &b).len()));
    assert_eq!(fields[2], int(union.len()));
    assert_eq!(fields[3], int(union.rank(65536)));
    assert_eq!(fields[4], int(u64::from(union.select(2).expect("third"))));
    // Portable-format size of the QME union's containers: key 0 is an array of 7 values, key 1
    // (the overlap of two runs) is materialised as a bitmap by the QME union where roaring-rs
    // would keep a run, and key 2 is the untouched run from `b`; plus the 17-byte run header.
    assert_eq!(fields[5], int(17 + 14 + 8192 + 6));
    assert_eq!(fields[6], EvalValue::Bool(true));
}
