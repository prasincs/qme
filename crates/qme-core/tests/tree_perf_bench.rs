//! Head-to-Head Pure-Rust Systems Performance & Memory Benchmarks:
//! Core-QME Lowered Data-Structure Designs vs Idiomatic Rust `std` / `Box` / `Rc<RefCell>` / `Arc`.
//!
//! Run in release mode with verbatim tables:
//!   `cargo test --release -p qme-core --test tree_perf_bench -- --nocapture`
//!
//! Run fast smoke validation in debug mode:
//!   `cargo test -p qme-core --test tree_perf_bench`

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::hint::black_box;
use std::mem::size_of;
use std::rc::{Rc, Weak};
use std::sync::Arc;
use std::time::{Duration, Instant};

// ============================================================================
// Deterministic PRNG (`xorshift64*`) & Formatting Helpers
// ============================================================================

struct XorShift64Star(u64);

impl XorShift64Star {
    fn new(seed: u64) -> Self {
        Self(if seed == 0 {
            0x9e37_79b9_7f4a_7c15
        } else {
            seed
        })
    }

    #[inline]
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    #[inline]
    fn next_usize(&mut self, bound: usize) -> usize {
        debug_assert!(bound > 0);
        (self.next_u64() as usize) % bound
    }

    fn shuffle<T>(&mut self, slice: &mut [T]) {
        for i in (1..slice.len()).rev() {
            let j = self.next_usize(i + 1);
            slice.swap(i, j);
        }
    }
}

#[inline]
fn ns_per_op(elapsed: Duration, ops: usize) -> f64 {
    elapsed.as_secs_f64() * 1e9 / (ops as f64)
}

#[inline]
fn mix_checksum(acc: u64, val: i64) -> u64 {
    acc.wrapping_mul(6_364_136_223_846_793_005)
        .wrapping_add((val as u64).wrapping_add(1))
}

/// Conservative estimate of `std::collections::BTreeSet<T>` bytes per element.
/// Rust's `std` B-Tree uses `B = 6` (up to 11 keys/node, ~75% avg fill ≈ 8.25 keys/leaf,
/// leaf node ≈ `11 * size_of::<T>() + 16`, plus ~15% overhead for internal nodes).
fn estimate_btreeset_bytes<T>(len: usize) -> usize {
    if len == 0 {
        return size_of::<BTreeSet<T>>();
    }
    let leaf_bytes = (11 * size_of::<T>() + 16).next_multiple_of(8);
    let est_leaves = len.div_ceil(8);
    let est_internal = est_leaves.div_ceil(8);
    let internal_bytes = leaf_bytes + 12 * size_of::<usize>();
    size_of::<BTreeSet<T>>() + est_leaves * leaf_bytes + est_internal * internal_bytes
}

// ============================================================================
// SUITE 1: Static Ordered Lookup (Cache & Branch Locality)
// ============================================================================

const SENTINEL: i64 = i64::MAX;

/// Core-QME Layout 1: 1-indexed Eytzinger BFS implicit binary tree.
/// Branchless descent (`k = 2*k + usize::from(v < target)`) + trailing-ones `lower_bound` recovery.
struct EytzingerTree {
    data: Vec<i64>,
}

impl EytzingerTree {
    fn from_sorted(sorted: &[i64]) -> Self {
        let mut data = vec![SENTINEL; sorted.len() + 1];
        let mut idx = 0usize;
        Self::fill(sorted, &mut data, 1, &mut idx);
        debug_assert_eq!(idx, sorted.len());
        Self { data }
    }

    fn fill(sorted: &[i64], data: &mut [i64], k: usize, idx: &mut usize) {
        if k < data.len() {
            Self::fill(sorted, data, 2 * k, idx);
            data[k] = sorted[*idx];
            *idx += 1;
            Self::fill(sorted, data, 2 * k + 1, idx);
        }
    }

    #[inline]
    fn lower_bound(&self, target: i64) -> i64 {
        let data = self.data.as_slice();
        let n = data.len();
        let mut k = 1usize;
        while k < n {
            k = (k << 1) + usize::from(data[k] < target);
        }
        let j = k >> (k.trailing_ones() + 1);
        data[j]
    }

    fn bytes_total(&self) -> usize {
        self.data.len() * size_of::<i64>()
    }
}

/// 32-byte-aligned 4-key contiguous node (2 nodes per 64B cache line).
#[repr(align(32))]
#[derive(Clone, Copy)]
struct Block4([i64; 4]);

/// 64-byte-aligned 8-key contiguous node (1 exact 64B cache line per node).
#[repr(align(64))]
#[derive(Clone, Copy)]
struct Block8([i64; 8]);

/// Core-QME Layout 2: 4-ary SIMD-friendly implicit flat B-Tree (zero pointers).
struct FlatBTree4 {
    nodes: Vec<Block4>,
}

impl FlatBTree4 {
    fn from_sorted(sorted: &[i64]) -> Self {
        let num_nodes = sorted.len().div_ceil(4);
        let mut nodes = vec![Block4([SENTINEL; 4]); num_nodes];
        let mut idx = 0usize;
        Self::fill(sorted, &mut nodes, 0, &mut idx);
        debug_assert_eq!(idx, sorted.len());
        Self { nodes }
    }

    fn fill(sorted: &[i64], nodes: &mut [Block4], node: usize, idx: &mut usize) {
        if node >= nodes.len() || *idx >= sorted.len() {
            return;
        }
        for slot in 0..4 {
            let child = 5 * node + 1 + slot;
            if child < nodes.len() {
                Self::fill(sorted, nodes, child, idx);
            }
            if *idx < sorted.len() {
                nodes[node].0[slot] = sorted[*idx];
                *idx += 1;
            }
        }
        let last_child = 5 * node + 5;
        if last_child < nodes.len() {
            Self::fill(sorted, nodes, last_child, idx);
        }
    }

    #[inline]
    fn lower_bound(&self, target: i64) -> i64 {
        let nodes = self.nodes.as_slice();
        let num_nodes = nodes.len();
        let mut node = 0usize;
        let mut best = SENTINEL;
        while node < num_nodes {
            let keys = &nodes[node].0;
            let slot = usize::from(keys[0] < target)
                + usize::from(keys[1] < target)
                + usize::from(keys[2] < target)
                + usize::from(keys[3] < target);
            let cand = if slot < 4 { keys[slot & 3] } else { SENTINEL };
            best = best.min(cand);
            node = 5 * node + 1 + slot;
        }
        best
    }

    fn bytes_total(&self) -> usize {
        self.nodes.len() * size_of::<Block4>()
    }
}

/// Core-QME Layout 3: 8-ary cache-line-aligned SIMD-friendly implicit flat B-Tree (zero pointers).
struct FlatBTree8 {
    nodes: Vec<Block8>,
}

impl FlatBTree8 {
    fn from_sorted(sorted: &[i64]) -> Self {
        let num_nodes = sorted.len().div_ceil(8);
        let mut nodes = vec![Block8([SENTINEL; 8]); num_nodes];
        let mut idx = 0usize;
        Self::fill(sorted, &mut nodes, 0, &mut idx);
        debug_assert_eq!(idx, sorted.len());
        Self { nodes }
    }

    fn fill(sorted: &[i64], nodes: &mut [Block8], node: usize, idx: &mut usize) {
        if node >= nodes.len() || *idx >= sorted.len() {
            return;
        }
        for slot in 0..8 {
            let child = 9 * node + 1 + slot;
            if child < nodes.len() {
                Self::fill(sorted, nodes, child, idx);
            }
            if *idx < sorted.len() {
                nodes[node].0[slot] = sorted[*idx];
                *idx += 1;
            }
        }
        let last_child = 9 * node + 9;
        if last_child < nodes.len() {
            Self::fill(sorted, nodes, last_child, idx);
        }
    }

    #[inline]
    fn lower_bound(&self, target: i64) -> i64 {
        let nodes = self.nodes.as_slice();
        let num_nodes = nodes.len();
        let mut node = 0usize;
        let mut best = SENTINEL;
        while node < num_nodes {
            let keys = &nodes[node].0;
            let slot = usize::from(keys[0] < target)
                + usize::from(keys[1] < target)
                + usize::from(keys[2] < target)
                + usize::from(keys[3] < target)
                + usize::from(keys[4] < target)
                + usize::from(keys[5] < target)
                + usize::from(keys[6] < target)
                + usize::from(keys[7] < target);
            let cand = if slot < 8 { keys[slot & 7] } else { SENTINEL };
            best = best.min(cand);
            node = 9 * node + 1 + slot;
        }
        best
    }

    fn bytes_total(&self) -> usize {
        self.nodes.len() * size_of::<Block8>()
    }
}

fn bench_1_for_size(n: usize, queries_count: usize, seed: u64) {
    let mut rng = XorShift64Star::new(seed);
    let mut sorted = Vec::with_capacity(n);
    let mut acc: i64 = 10;
    for _ in 0..n {
        acc += 1 + (rng.next_u64() & 7) as i64;
        sorted.push(acc);
    }
    let max_key = *sorted.last().unwrap_or(&10);

    // Deterministic mixed query set: exact hits, in-between gaps, below-min, and above-max.
    let mut queries = Vec::with_capacity(queries_count);
    for i in 0..queries_count {
        let q = match i & 15 {
            0 => sorted[rng.next_usize(n)],
            1 => 0,             // below min
            2 => max_key + 100, // above max -> SENTINEL
            _ => (rng.next_u64() % ((max_key as u64) + 32)) as i64,
        };
        queries.push(q);
    }

    let btree: BTreeSet<i64> = sorted.iter().copied().collect();
    let eytz = EytzingerTree::from_sorted(&sorted);
    let b4 = FlatBTree4::from_sorted(&sorted);
    let b8 = FlatBTree8::from_sorted(&sorted);

    // 1. std::collections::BTreeSet<i64>
    let t0 = Instant::now();
    let (mut chk_bt, mut hits_bt) = (0u64, 0usize);
    for &q in &queries {
        let res = btree
            .range(black_box(q)..)
            .next()
            .copied()
            .unwrap_or(SENTINEL);
        hits_bt += usize::from(res == q);
        chk_bt = mix_checksum(chk_bt, res);
    }
    let dt_bt = t0.elapsed();
    black_box((chk_bt, hits_bt));

    // 2. Vec<i64>::binary_search
    let t0 = Instant::now();
    let (mut chk_vec, mut hits_vec) = (0u64, 0usize);
    for &q in &queries {
        let q = black_box(q);
        let res = match sorted.binary_search(&q) {
            Ok(i) => sorted[i],
            Err(i) => sorted.get(i).copied().unwrap_or(SENTINEL),
        };
        hits_vec += usize::from(res == q);
        chk_vec = mix_checksum(chk_vec, res);
    }
    let dt_vec = t0.elapsed();
    black_box((chk_vec, hits_vec));

    // 3. Core-QME Eytzinger BFS flat array
    let t0 = Instant::now();
    let (mut chk_eytz, mut hits_eytz) = (0u64, 0usize);
    for &q in &queries {
        let res = eytz.lower_bound(black_box(q));
        hits_eytz += usize::from(res == q);
        chk_eytz = mix_checksum(chk_eytz, res);
    }
    let dt_eytz = t0.elapsed();
    black_box((chk_eytz, hits_eytz));

    // 4. Core-QME 4-ary flat implicit B-Tree
    let t0 = Instant::now();
    let (mut chk_b4, mut hits_b4) = (0u64, 0usize);
    for &q in &queries {
        let res = b4.lower_bound(black_box(q));
        hits_b4 += usize::from(res == q);
        chk_b4 = mix_checksum(chk_b4, res);
    }
    let dt_b4 = t0.elapsed();
    black_box((chk_b4, hits_b4));

    // 5. Core-QME 8-ary flat implicit B-Tree
    let t0 = Instant::now();
    let (mut chk_b8, mut hits_b8) = (0u64, 0usize);
    for &q in &queries {
        let res = b8.lower_bound(black_box(q));
        hits_b8 += usize::from(res == q);
        chk_b8 = mix_checksum(chk_b8, res);
    }
    let dt_b8 = t0.elapsed();
    black_box((chk_b8, hits_b8));

    // Strict differential verification across ALL 5 structures!
    assert_eq!(chk_vec, chk_bt, "Vec::binary_search checksum mismatch");
    assert_eq!(hits_vec, hits_bt, "Vec::binary_search hits mismatch");
    assert_eq!(chk_eytz, chk_bt, "Eytzinger checksum mismatch");
    assert_eq!(hits_eytz, hits_bt, "Eytzinger hits mismatch");
    assert_eq!(chk_b4, chk_bt, "FlatBTree4 checksum mismatch");
    assert_eq!(hits_b4, hits_bt, "FlatBTree4 hits mismatch");
    assert_eq!(chk_b8, chk_bt, "FlatBTree8 checksum mismatch");
    assert_eq!(hits_b8, hits_bt, "FlatBTree8 hits mismatch");

    let ns_bt = ns_per_op(dt_bt, queries_count);
    let ns_vec = ns_per_op(dt_vec, queries_count);
    let ns_eytz = ns_per_op(dt_eytz, queries_count);
    let ns_b4 = ns_per_op(dt_b4, queries_count);
    let ns_b8 = ns_per_op(dt_b8, queries_count);

    let kb_bt = estimate_btreeset_bytes::<i64>(n) as f64 / 1024.0;
    let kb_vec = (sorted.len() * size_of::<i64>()) as f64 / 1024.0;
    let kb_eytz = eytz.bytes_total() as f64 / 1024.0;
    let kb_b4 = b4.bytes_total() as f64 / 1024.0;
    let kb_b8 = b8.bytes_total() as f64 / 1024.0;

    println!(
        "\n--- Bench 1 (N = {n}, Q = {queries_count} random lower_bound lookups, exact hits = {hits_bt}, checksum = {chk_bt:#018x}) ---"
    );
    println!(
        "| {:<32} | {:>10} | {:>10} | {:>11} | {:>10} |",
        "Implementation", "ns/lookup", "vs Vec", "vs BTreeSet", "Mem (KiB)"
    );
    println!(
        "|{:-<34}|{:-<12}|{:-<12}|{:-<13}|{:-<12}|",
        "", "", "", "", ""
    );
    let rows = [
        ("std::BTreeSet<i64>", ns_bt, kb_bt),
        ("Vec<i64>::binary_search", ns_vec, kb_vec),
        ("Core-QME Eytzinger BFS", ns_eytz, kb_eytz),
        ("Core-QME 4-ary Flat B-Tree", ns_b4, kb_b4),
        ("Core-QME 8-ary Flat B-Tree", ns_b8, kb_b8),
    ];
    for (name, ns, kb) in rows {
        println!(
            "| {:<32} | {:>10.2} | {:>9.2}x | {:>10.2}x | {:>10.1} |",
            name,
            ns,
            ns_vec / ns,
            ns_bt / ns,
            kb
        );
    }
}

fn bench_1_static_ordered_lookup() {
    #[cfg(not(debug_assertions))]
    let (n1, n2, q) = (65_536usize, 524_288usize, 250_000usize);
    #[cfg(debug_assertions)]
    let (n1, n2, q) = (1_024usize, 4_096usize, 2_000usize);

    bench_1_for_size(n1, q, 0x1111_2222_3333_4444);
    bench_1_for_size(n2, q, 0x5555_6666_7777_8888);
}

// ============================================================================
// SUITE 2: Dynamic Parent-Pointer Splay Tree vs Rust Baselines
// ============================================================================

type NodeRc = Rc<RefCell<RcSplayNode>>;
type NodeWeak = Weak<RefCell<RcSplayNode>>;

struct RcSplayNode {
    key: i64,
    left: Option<NodeRc>,
    right: Option<NodeRc>,
    parent: NodeWeak,
}

/// Idiomatic safe Rust parent-pointer bottom-up Sleator-Tarjan Splay Tree using `Rc<RefCell>` + `Weak`.
struct RcSplayTree {
    root: Option<NodeRc>,
    len: usize,
}

impl Drop for RcSplayTree {
    fn drop(&mut self) {
        let mut stack = Vec::new();
        if let Some(root) = self.root.take() {
            stack.push(root);
        }
        while let Some(node) = stack.pop() {
            let mut guard = node.borrow_mut();
            if let Some(l) = guard.left.take() {
                stack.push(l);
            }
            if let Some(r) = guard.right.take() {
                stack.push(r);
            }
        }
    }
}

impl RcSplayTree {
    fn new() -> Self {
        Self { root: None, len: 0 }
    }

    fn rotate_left(&mut self, x: &NodeRc) {
        let y = x.borrow().right.clone();
        let Some(y) = y else {
            return;
        };
        let p = x.borrow().parent.upgrade();
        let b = y.borrow().left.clone();

        x.borrow_mut().right = b.clone();
        if let Some(ref b_rc) = b {
            b_rc.borrow_mut().parent = Rc::downgrade(x);
        }
        y.borrow_mut().parent = p.as_ref().map(Rc::downgrade).unwrap_or_default();
        match p {
            None => self.root = Some(y.clone()),
            Some(ref p_rc) => {
                let is_left = p_rc
                    .borrow()
                    .left
                    .as_ref()
                    .is_some_and(|l| Rc::ptr_eq(l, x));
                if is_left {
                    p_rc.borrow_mut().left = Some(y.clone());
                } else {
                    p_rc.borrow_mut().right = Some(y.clone());
                }
            }
        }
        y.borrow_mut().left = Some(x.clone());
        x.borrow_mut().parent = Rc::downgrade(&y);
    }

    fn rotate_right(&mut self, x: &NodeRc) {
        let y = x.borrow().left.clone();
        let Some(y) = y else {
            return;
        };
        let p = x.borrow().parent.upgrade();
        let b = y.borrow().right.clone();

        x.borrow_mut().left = b.clone();
        if let Some(ref b_rc) = b {
            b_rc.borrow_mut().parent = Rc::downgrade(x);
        }
        y.borrow_mut().parent = p.as_ref().map(Rc::downgrade).unwrap_or_default();
        match p {
            None => self.root = Some(y.clone()),
            Some(ref p_rc) => {
                let is_left = p_rc
                    .borrow()
                    .left
                    .as_ref()
                    .is_some_and(|l| Rc::ptr_eq(l, x));
                if is_left {
                    p_rc.borrow_mut().left = Some(y.clone());
                } else {
                    p_rc.borrow_mut().right = Some(y.clone());
                }
            }
        }
        y.borrow_mut().right = Some(x.clone());
        x.borrow_mut().parent = Rc::downgrade(&y);
    }

    fn splay(&mut self, x: &NodeRc) {
        loop {
            let p = x.borrow().parent.upgrade();
            let Some(p) = p else {
                break;
            };
            let g = p.borrow().parent.upgrade();
            let x_is_left = p
                .borrow()
                .left
                .as_ref()
                .is_some_and(|l| Rc::ptr_eq(l, x));
            match g {
                None => {
                    if x_is_left {
                        self.rotate_right(&p);
                    } else {
                        self.rotate_left(&p);
                    }
                }
                Some(g_rc) => {
                    let p_is_left = g_rc
                        .borrow()
                        .left
                        .as_ref()
                        .is_some_and(|l| Rc::ptr_eq(l, &p));
                    match (x_is_left, p_is_left) {
                        (true, true) => {
                            self.rotate_right(&g_rc);
                            self.rotate_right(&p);
                        }
                        (false, false) => {
                            self.rotate_left(&g_rc);
                            self.rotate_left(&p);
                        }
                        (true, false) => {
                            self.rotate_right(&p);
                            self.rotate_left(&g_rc);
                        }
                        (false, true) => {
                            self.rotate_left(&p);
                            self.rotate_right(&g_rc);
                        }
                    }
                }
            }
        }
    }

    fn insert(&mut self, key: i64) {
        let Some(mut cur) = self.root.clone() else {
            self.root = Some(Rc::new(RefCell::new(RcSplayNode {
                key,
                left: None,
                right: None,
                parent: Weak::new(),
            })));
            self.len = 1;
            return;
        };

        loop {
            let ck = cur.borrow().key;
            if key == ck {
                self.splay(&cur);
                return;
            }
            let next = if key < ck {
                cur.borrow().left.clone()
            } else {
                cur.borrow().right.clone()
            };
            match next {
                Some(n) => cur = n,
                None => {
                    let node = Rc::new(RefCell::new(RcSplayNode {
                        key,
                        left: None,
                        right: None,
                        parent: Rc::downgrade(&cur),
                    }));
                    if key < ck {
                        cur.borrow_mut().left = Some(node.clone());
                    } else {
                        cur.borrow_mut().right = Some(node.clone());
                    }
                    self.len += 1;
                    self.splay(&node);
                    return;
                }
            }
        }
    }

    fn find(&mut self, key: i64) -> bool {
        let Some(mut cur) = self.root.clone() else {
            return false;
        };
        let mut found = false;
        loop {
            let ck = cur.borrow().key;
            if key == ck {
                found = true;
                break;
            }
            let next = if key < ck {
                cur.borrow().left.clone()
            } else {
                cur.borrow().right.clone()
            };
            match next {
                Some(n) => cur = n,
                None => break,
            }
        }
        self.splay(&cur);
        found
    }

    fn bytes_per_node() -> usize {
        // RcInner = strong (usize) + weak (usize) + RefCell<RcSplayNode>
        2 * size_of::<usize>() + size_of::<RefCell<RcSplayNode>>()
    }
}

const NONE_IDX: i32 = -1;

#[derive(Clone, Copy)]
struct ArenaSplayNode {
    key: i64,
    left: i32,
    right: i32,
    parent: i32,
}

/// Core-QME lowered Flat `unique` Arena bottom-up Sleator-Tarjan Splay Tree.
/// Zero `Box`, zero `Rc<RefCell>`, compact `i32` indices (24 bytes/node).
struct ArenaSplayTree {
    nodes: Vec<ArenaSplayNode>,
    root: i32,
}

impl ArenaSplayTree {
    fn with_capacity(cap: usize) -> Self {
        Self {
            nodes: Vec::with_capacity(cap),
            root: NONE_IDX,
        }
    }

    #[inline]
    fn rotate_left(&mut self, x: i32) {
        let xu = x as usize;
        let y = self.nodes[xu].right;
        if y == NONE_IDX {
            return;
        }
        let yu = y as usize;
        let p = self.nodes[xu].parent;
        let b = self.nodes[yu].left;

        self.nodes[xu].right = b;
        if b != NONE_IDX {
            self.nodes[b as usize].parent = x;
        }
        self.nodes[yu].parent = p;
        if p == NONE_IDX {
            self.root = y;
        } else {
            let pu = p as usize;
            if self.nodes[pu].left == x {
                self.nodes[pu].left = y;
            } else {
                self.nodes[pu].right = y;
            }
        }
        self.nodes[yu].left = x;
        self.nodes[xu].parent = y;
    }

    #[inline]
    fn rotate_right(&mut self, x: i32) {
        let xu = x as usize;
        let y = self.nodes[xu].left;
        if y == NONE_IDX {
            return;
        }
        let yu = y as usize;
        let p = self.nodes[xu].parent;
        let b = self.nodes[yu].right;

        self.nodes[xu].left = b;
        if b != NONE_IDX {
            self.nodes[b as usize].parent = x;
        }
        self.nodes[yu].parent = p;
        if p == NONE_IDX {
            self.root = y;
        } else {
            let pu = p as usize;
            if self.nodes[pu].left == x {
                self.nodes[pu].left = y;
            } else {
                self.nodes[pu].right = y;
            }
        }
        self.nodes[yu].right = x;
        self.nodes[xu].parent = y;
    }

    #[inline]
    fn splay(&mut self, x: i32) {
        loop {
            let p = self.nodes[x as usize].parent;
            if p == NONE_IDX {
                break;
            }
            let pu = p as usize;
            let g = self.nodes[pu].parent;
            let x_is_left = self.nodes[pu].left == x;
            if g == NONE_IDX {
                if x_is_left {
                    self.rotate_right(p);
                } else {
                    self.rotate_left(p);
                }
            } else {
                let p_is_left = self.nodes[g as usize].left == p;
                match (x_is_left, p_is_left) {
                    (true, true) => {
                        self.rotate_right(g);
                        self.rotate_right(p);
                    }
                    (false, false) => {
                        self.rotate_left(g);
                        self.rotate_left(p);
                    }
                    (true, false) => {
                        self.rotate_right(p);
                        self.rotate_left(g);
                    }
                    (false, true) => {
                        self.rotate_left(p);
                        self.rotate_right(g);
                    }
                }
            }
        }
    }

    fn insert(&mut self, key: i64) {
        if self.root == NONE_IDX {
            self.nodes.push(ArenaSplayNode {
                key,
                left: NONE_IDX,
                right: NONE_IDX,
                parent: NONE_IDX,
            });
            self.root = 0;
            return;
        }
        let mut cur = self.root;
        loop {
            let cu = cur as usize;
            let ck = self.nodes[cu].key;
            if key == ck {
                self.splay(cur);
                return;
            }
            let next = if key < ck {
                self.nodes[cu].left
            } else {
                self.nodes[cu].right
            };
            if next != NONE_IDX {
                cur = next;
            } else {
                let idx = self.nodes.len() as i32;
                self.nodes.push(ArenaSplayNode {
                    key,
                    left: NONE_IDX,
                    right: NONE_IDX,
                    parent: cur,
                });
                if key < ck {
                    self.nodes[cu].left = idx;
                } else {
                    self.nodes[cu].right = idx;
                }
                self.splay(idx);
                return;
            }
        }
    }

    #[inline]
    fn find(&mut self, key: i64) -> bool {
        if self.root == NONE_IDX {
            return false;
        }
        let mut cur = self.root;
        let mut found = false;
        loop {
            let cu = cur as usize;
            let ck = self.nodes[cu].key;
            if key == ck {
                found = true;
                break;
            }
            let next = if key < ck {
                self.nodes[cu].left
            } else {
                self.nodes[cu].right
            };
            if next != NONE_IDX {
                cur = next;
            } else {
                break;
            }
        }
        self.splay(cur);
        found
    }

    fn bytes_per_node() -> usize {
        size_of::<ArenaSplayNode>()
    }
}

fn bench_2_splay_tree_parent_ptrs() {
    #[cfg(not(debug_assertions))]
    let (n, q_zipf, q_unif) = (16_384usize, 100_000usize, 100_000usize);
    #[cfg(debug_assertions)]
    let (n, q_zipf, q_unif) = (512usize, 2_000usize, 2_000usize);

    let mut rng = XorShift64Star::new(0x2222_3333_4444_5555);
    let mut keys: Vec<i64> = (0..n).map(|i| (i as i64) * 2).collect();
    rng.shuffle(&mut keys);

    // Hot set of 32 keys (90% of Zipf/90-10 workload hits these hot keys; 10% uniform over 0..2N)
    let hot_count = 32usize.min(n);
    let hot_keys: Vec<i64> = keys[..hot_count].to_vec();

    let mut zipf_queries = Vec::with_capacity(q_zipf);
    for _ in 0..q_zipf {
        let q = if rng.next_usize(10) < 9 {
            // Skewed within the hot working set (squared index biases toward top hot keys)
            let r = rng.next_usize(hot_count);
            let skewed = (r * r) / hot_count;
            hot_keys[skewed]
        } else {
            rng.next_usize(2 * n) as i64
        };
        zipf_queries.push(q);
    }

    let mut unif_queries = Vec::with_capacity(q_unif);
    for _ in 0..q_unif {
        unif_queries.push(rng.next_usize(2 * n) as i64);
    }

    // Build all three structures with identical key set
    let mut btree = BTreeSet::new();
    let mut rc_splay = RcSplayTree::new();
    let mut arena_splay = ArenaSplayTree::with_capacity(n);
    for &k in &keys {
        btree.insert(k);
        rc_splay.insert(k);
        arena_splay.insert(k);
    }
    assert_eq!(btree.len(), n);
    assert_eq!(rc_splay.len, n);
    assert_eq!(arena_splay.nodes.len(), n);

    // --- Workload A: Zipfian / 90-10 hot-key lookups ---
    let t0 = Instant::now();
    let mut hits_bt_z = 0usize;
    for &q in &zipf_queries {
        hits_bt_z += usize::from(btree.contains(&black_box(q)));
    }
    let dt_bt_z = t0.elapsed();
    black_box(hits_bt_z);

    let t0 = Instant::now();
    let mut hits_rc_z = 0usize;
    for &q in &zipf_queries {
        hits_rc_z += usize::from(rc_splay.find(black_box(q)));
    }
    let dt_rc_z = t0.elapsed();
    black_box(hits_rc_z);

    let t0 = Instant::now();
    let mut hits_ar_z = 0usize;
    for &q in &zipf_queries {
        hits_ar_z += usize::from(arena_splay.find(black_box(q)));
    }
    let dt_ar_z = t0.elapsed();
    black_box(hits_ar_z);

    assert_eq!(hits_rc_z, hits_bt_z, "RcSplay Zipf hit count mismatch");
    assert_eq!(hits_ar_z, hits_bt_z, "ArenaSplay Zipf hit count mismatch");

    // --- Workload B: Uniform random lookups ---
    let t0 = Instant::now();
    let mut hits_bt_u = 0usize;
    for &q in &unif_queries {
        hits_bt_u += usize::from(btree.contains(&black_box(q)));
    }
    let dt_bt_u = t0.elapsed();
    black_box(hits_bt_u);

    let t0 = Instant::now();
    let mut hits_rc_u = 0usize;
    for &q in &unif_queries {
        hits_rc_u += usize::from(rc_splay.find(black_box(q)));
    }
    let dt_rc_u = t0.elapsed();
    black_box(hits_rc_u);

    let t0 = Instant::now();
    let mut hits_ar_u = 0usize;
    for &q in &unif_queries {
        hits_ar_u += usize::from(arena_splay.find(black_box(q)));
    }
    let dt_ar_u = t0.elapsed();
    black_box(hits_ar_u);

    assert_eq!(hits_rc_u, hits_bt_u, "RcSplay Uniform hit count mismatch");
    assert_eq!(hits_ar_u, hits_bt_u, "ArenaSplay Uniform hit count mismatch");

    let ns_bt_z = ns_per_op(dt_bt_z, q_zipf);
    let ns_rc_z = ns_per_op(dt_rc_z, q_zipf);
    let ns_ar_z = ns_per_op(dt_ar_z, q_zipf);

    let ns_bt_u = ns_per_op(dt_bt_u, q_unif);
    let ns_rc_u = ns_per_op(dt_rc_u, q_unif);
    let ns_ar_u = ns_per_op(dt_ar_u, q_unif);

    let bpn_bt = (estimate_btreeset_bytes::<i64>(n) as f64) / (n as f64);
    let bpn_rc = RcSplayTree::bytes_per_node() as f64;
    let bpn_ar = ArenaSplayTree::bytes_per_node() as f64;

    println!(
        "\n--- Bench 2: Dynamic Parent-Pointer Splay Tree (N = {n}, Zipf/90-10 = {q_zipf} [hits={hits_bt_z}], Uniform = {q_unif} [hits={hits_bt_u}]) ---"
    );
    println!(
        "| {:<34} | {:>12} | {:>12} | {:>13} | {:>11} |",
        "Implementation", "Zipf ns/op", "Unif ns/op", "vs Rc (Z/U)", "Bytes/node"
    );
    println!(
        "|{:-<36}|{:-<14}|{:-<14}|{:-<15}|{:-<13}|",
        "", "", "", "", ""
    );
    println!(
        "| {:<34} | {:>12.2} | {:>12.2} | {:>5.2}x/{:>5.2}x | {:>10.1}* |",
        "std::BTreeSet<i64> (non-splaying)",
        ns_bt_z,
        ns_bt_u,
        ns_rc_z / ns_bt_z,
        ns_rc_u / ns_bt_u,
        bpn_bt
    );
    println!(
        "| {:<34} | {:>12.2} | {:>12.2} | {:>5.2}x/{:>5.2}x | {:>10.1}  |",
        "Safe Rust Rc<RefCell<SplayNode>>",
        ns_rc_z,
        ns_rc_u,
        1.00,
        1.00,
        bpn_rc
    );
    println!(
        "| {:<34} | {:>12.2} | {:>12.2} | {:>5.2}x/{:>5.2}x | {:>10.1}  |",
        "Core-QME Flat unique Arena Splay",
        ns_ar_z,
        ns_ar_u,
        ns_rc_z / ns_ar_z,
        ns_rc_u / ns_ar_u,
        bpn_ar
    );
    println!(
        "  (*std::BTreeSet bytes/key is estimated from B=6 node layout; Rc<RefCell> excludes allocator metadata)"
    );
}

// ============================================================================
// SUITE 3: Red-Black Tree Insert/Balance (`Box` vs `Arc::make_mut` vs Perceus FBIP Arena)
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
enum Color {
    Black = 0,
    Red = 1,
}

// --- 3A. Functional Okasaki `Box<RbBoxNode>` (unpacks/reboxes along path & balance) ---

enum BoxRb {
    Leaf,
    Node(Box<BoxRbNode>),
}

struct BoxRbNode {
    color: Color,
    left: BoxRb,
    key: i64,
    right: BoxRb,
}

impl BoxRb {
    fn balance(color: Color, left: BoxRb, key: i64, right: BoxRb) -> BoxRb {
        if color == Color::Black {
            // Case 1 (LL) & Case 2 (LR)
            if let BoxRb::Node(l_box) = left {
                if l_box.color == Color::Red {
                    let BoxRbNode {
                        left: ll,
                        key: y_or_x,
                        right: lr,
                        ..
                    } = *l_box;
                    if let BoxRb::Node(ll_box) = ll {
                        if ll_box.color == Color::Red {
                            let BoxRbNode {
                                left: a,
                                key: x,
                                right: b,
                                ..
                            } = *ll_box;
                            return BoxRb::Node(Box::new(BoxRbNode {
                                color: Color::Red,
                                left: BoxRb::Node(Box::new(BoxRbNode {
                                    color: Color::Black,
                                    left: a,
                                    key: x,
                                    right: b,
                                })),
                                key: y_or_x,
                                right: BoxRb::Node(Box::new(BoxRbNode {
                                    color: Color::Black,
                                    left: lr,
                                    key,
                                    right,
                                })),
                            }));
                        } else {
                            let ll_restored = BoxRb::Node(ll_box);
                            if let BoxRb::Node(lr_box) = lr {
                                if lr_box.color == Color::Red {
                                    let BoxRbNode {
                                        left: b,
                                        key: y,
                                        right: c,
                                        ..
                                    } = *lr_box;
                                    return BoxRb::Node(Box::new(BoxRbNode {
                                        color: Color::Red,
                                        left: BoxRb::Node(Box::new(BoxRbNode {
                                            color: Color::Black,
                                            left: ll_restored,
                                            key: y_or_x,
                                            right: b,
                                        })),
                                        key: y,
                                        right: BoxRb::Node(Box::new(BoxRbNode {
                                            color: Color::Black,
                                            left: c,
                                            key,
                                            right,
                                        })),
                                    }));
                                }
                                let left_restored = BoxRb::Node(Box::new(BoxRbNode {
                                    color: Color::Red,
                                    left: ll_restored,
                                    key: y_or_x,
                                    right: BoxRb::Node(lr_box),
                                }));
                                return Self::balance_right(color, left_restored, key, right);
                            }
                            let left_restored = BoxRb::Node(Box::new(BoxRbNode {
                                color: Color::Red,
                                left: ll_restored,
                                key: y_or_x,
                                right: lr,
                            }));
                            return Self::balance_right(color, left_restored, key, right);
                        }
                    } else if let BoxRb::Node(lr_box) = lr {
                        if lr_box.color == Color::Red {
                            let BoxRbNode {
                                left: b,
                                key: y,
                                right: c,
                                ..
                            } = *lr_box;
                            return BoxRb::Node(Box::new(BoxRbNode {
                                color: Color::Red,
                                left: BoxRb::Node(Box::new(BoxRbNode {
                                    color: Color::Black,
                                    left: ll,
                                    key: y_or_x,
                                    right: b,
                                })),
                                key: y,
                                right: BoxRb::Node(Box::new(BoxRbNode {
                                    color: Color::Black,
                                    left: c,
                                    key,
                                    right,
                                })),
                            }));
                        }
                        let left_restored = BoxRb::Node(Box::new(BoxRbNode {
                            color: Color::Red,
                            left: ll,
                            key: y_or_x,
                            right: BoxRb::Node(lr_box),
                        }));
                        return Self::balance_right(color, left_restored, key, right);
                    }
                    let left_restored = BoxRb::Node(Box::new(BoxRbNode {
                        color: Color::Red,
                        left: ll,
                        key: y_or_x,
                        right: lr,
                    }));
                    return Self::balance_right(color, left_restored, key, right);
                }
                return Self::balance_right(color, BoxRb::Node(l_box), key, right);
            }
            return Self::balance_right(color, left, key, right);
        }
        BoxRb::Node(Box::new(BoxRbNode {
            color,
            left,
            key,
            right,
        }))
    }

    fn balance_right(color: Color, left: BoxRb, key: i64, right: BoxRb) -> BoxRb {
        if let BoxRb::Node(r_box) = right {
            if r_box.color == Color::Red {
                let BoxRbNode {
                    left: rl,
                    key: y_or_z,
                    right: rr,
                    ..
                } = *r_box;
                if let BoxRb::Node(rl_box) = rl {
                    if rl_box.color == Color::Red {
                        let BoxRbNode {
                            left: b,
                            key: y,
                            right: c,
                            ..
                        } = *rl_box;
                        return BoxRb::Node(Box::new(BoxRbNode {
                            color: Color::Red,
                            left: BoxRb::Node(Box::new(BoxRbNode {
                                color: Color::Black,
                                left,
                                key,
                                right: b,
                            })),
                            key: y,
                            right: BoxRb::Node(Box::new(BoxRbNode {
                                color: Color::Black,
                                left: c,
                                key: y_or_z,
                                right: rr,
                            })),
                        }));
                    }
                    let rl_restored = BoxRb::Node(rl_box);
                    if let BoxRb::Node(rr_box) = rr {
                        if rr_box.color == Color::Red {
                            let BoxRbNode {
                                left: c,
                                key: z,
                                right: d,
                                ..
                            } = *rr_box;
                            return BoxRb::Node(Box::new(BoxRbNode {
                                color: Color::Red,
                                left: BoxRb::Node(Box::new(BoxRbNode {
                                    color: Color::Black,
                                    left,
                                    key,
                                    right: rl_restored,
                                })),
                                key: y_or_z,
                                right: BoxRb::Node(Box::new(BoxRbNode {
                                    color: Color::Black,
                                    left: c,
                                    key: z,
                                    right: d,
                                })),
                            }));
                        }
                        return BoxRb::Node(Box::new(BoxRbNode {
                            color,
                            left,
                            key,
                            right: BoxRb::Node(Box::new(BoxRbNode {
                                color: Color::Red,
                                left: rl_restored,
                                key: y_or_z,
                                right: BoxRb::Node(rr_box),
                            })),
                        }));
                    }
                    return BoxRb::Node(Box::new(BoxRbNode {
                        color,
                        left,
                        key,
                        right: BoxRb::Node(Box::new(BoxRbNode {
                            color: Color::Red,
                            left: rl_restored,
                            key: y_or_z,
                            right: rr,
                        })),
                    }));
                } else if let BoxRb::Node(rr_box) = rr {
                    if rr_box.color == Color::Red {
                        let BoxRbNode {
                            left: c,
                            key: z,
                            right: d,
                            ..
                        } = *rr_box;
                        return BoxRb::Node(Box::new(BoxRbNode {
                            color: Color::Red,
                            left: BoxRb::Node(Box::new(BoxRbNode {
                                color: Color::Black,
                                left,
                                key,
                                right: rl,
                            })),
                            key: y_or_z,
                            right: BoxRb::Node(Box::new(BoxRbNode {
                                color: Color::Black,
                                left: c,
                                key: z,
                                right: d,
                            })),
                        }));
                    }
                    return BoxRb::Node(Box::new(BoxRbNode {
                        color,
                        left,
                        key,
                        right: BoxRb::Node(Box::new(BoxRbNode {
                            color: Color::Red,
                            left: rl,
                            key: y_or_z,
                            right: BoxRb::Node(rr_box),
                        })),
                    }));
                }
                return BoxRb::Node(Box::new(BoxRbNode {
                    color,
                    left,
                    key,
                    right: BoxRb::Node(Box::new(BoxRbNode {
                        color: Color::Red,
                        left: rl,
                        key: y_or_z,
                        right: rr,
                    })),
                }));
            }
            return BoxRb::Node(Box::new(BoxRbNode {
                color,
                left,
                key,
                right: BoxRb::Node(r_box),
            }));
        }
        BoxRb::Node(Box::new(BoxRbNode {
            color,
            left,
            key,
            right,
        }))
    }

    fn insert_inner(self, x: i64) -> BoxRb {
        match self {
            BoxRb::Leaf => BoxRb::Node(Box::new(BoxRbNode {
                color: Color::Red,
                left: BoxRb::Leaf,
                key: x,
                right: BoxRb::Leaf,
            })),
            BoxRb::Node(node) => {
                let BoxRbNode {
                    color,
                    left,
                    key,
                    right,
                } = *node;
                if x < key {
                    Self::balance(color, left.insert_inner(x), key, right)
                } else if x > key {
                    Self::balance(color, left, key, right.insert_inner(x))
                } else {
                    BoxRb::Node(Box::new(BoxRbNode {
                        color,
                        left,
                        key,
                        right,
                    }))
                }
            }
        }
    }

    fn insert(self, x: i64) -> BoxRb {
        match self.insert_inner(x) {
            BoxRb::Leaf => BoxRb::Leaf,
            BoxRb::Node(mut root) => {
                root.color = Color::Black;
                BoxRb::Node(root)
            }
        }
    }

    fn verify_and_collect(&self, out: &mut Vec<i64>) -> usize {
        match self {
            BoxRb::Leaf => 1,
            BoxRb::Node(n) => {
                if n.color == Color::Red {
                    if let BoxRb::Node(l) = &n.left {
                        assert_ne!(l.color, Color::Red, "BoxRb red-red left violation");
                    }
                    if let BoxRb::Node(r) = &n.right {
                        assert_ne!(r.color, Color::Red, "BoxRb red-red right violation");
                    }
                }
                let bh_l = n.left.verify_and_collect(out);
                out.push(n.key);
                let bh_r = n.right.verify_and_collect(out);
                assert_eq!(bh_l, bh_r, "BoxRb black-height mismatch");
                bh_l + usize::from(n.color == Color::Black)
            }
        }
    }
}

// --- 3B. Persistent CoW `Arc<ArcRbNode>` using `Arc::make_mut` on every path node ---

#[derive(Clone)]
enum ArcRb {
    Leaf,
    Node(Arc<ArcRbNode>),
}

#[derive(Clone)]
struct ArcRbNode {
    color: Color,
    left: ArcRb,
    key: i64,
    right: ArcRb,
}

impl ArcRb {
    #[inline]
    fn is_red(&self) -> bool {
        matches!(self, ArcRb::Node(n) if n.color == Color::Red)
    }

    fn balance_in_place(tree: &mut ArcRb) {
        let ArcRb::Node(root_arc) = tree else {
            return;
        };
        if root_arc.color != Color::Black {
            return;
        }

        // Check LL / LR
        let left_is_red = root_arc.left.is_red();
        if left_is_red {
            let ll_red = matches!(&root_arc.left, ArcRb::Node(l) if l.left.is_red());
            let lr_red = matches!(&root_arc.left, ArcRb::Node(l) if l.right.is_red());
            if ll_red {
                // Case 1 (LL)
                let z_node = Arc::make_mut(root_arc);
                let mut l_tree = std::mem::replace(&mut z_node.left, ArcRb::Leaf);
                let ArcRb::Node(ref mut l_arc) = l_tree else {
                    unreachable!();
                };
                let l_node = Arc::make_mut(l_arc);
                let mut ll_tree = std::mem::replace(&mut l_node.left, ArcRb::Leaf);
                let c_tree = std::mem::replace(&mut l_node.right, ArcRb::Leaf);
                let y = l_node.key;
                if let ArcRb::Node(ref mut ll_arc) = ll_tree {
                    Arc::make_mut(ll_arc).color = Color::Black;
                }
                z_node.left = c_tree;
                let z_tree = std::mem::replace(tree, ArcRb::Leaf);
                *tree = ArcRb::Node(Arc::new(ArcRbNode {
                    color: Color::Red,
                    left: ll_tree,
                    key: y,
                    right: z_tree,
                }));
                return;
            }
            if lr_red {
                // Case 2 (LR)
                let z_node = Arc::make_mut(root_arc);
                let mut l_tree = std::mem::replace(&mut z_node.left, ArcRb::Leaf);
                let ArcRb::Node(ref mut l_arc) = l_tree else {
                    unreachable!();
                };
                let l_node = Arc::make_mut(l_arc);
                let mut lr_tree = std::mem::replace(&mut l_node.right, ArcRb::Leaf);
                let ArcRb::Node(ref mut lr_arc) = lr_tree else {
                    unreachable!();
                };
                let lr_node = Arc::make_mut(lr_arc);
                let b_tree = std::mem::replace(&mut lr_node.left, ArcRb::Leaf);
                let c_tree = std::mem::replace(&mut lr_node.right, ArcRb::Leaf);
                let y = lr_node.key;
                l_node.color = Color::Black;
                l_node.right = b_tree;
                z_node.left = c_tree;
                let z_tree = std::mem::replace(tree, ArcRb::Leaf);
                *tree = ArcRb::Node(Arc::new(ArcRbNode {
                    color: Color::Red,
                    left: l_tree,
                    key: y,
                    right: z_tree,
                }));
                return;
            }
        }

        // Check RL / RR
        let right_is_red = root_arc.right.is_red();
        if right_is_red {
            let rl_red = matches!(&root_arc.right, ArcRb::Node(r) if r.left.is_red());
            let rr_red = matches!(&root_arc.right, ArcRb::Node(r) if r.right.is_red());
            if rl_red {
                // Case 3 (RL)
                let z_node = Arc::make_mut(root_arc);
                let mut r_tree = std::mem::replace(&mut z_node.right, ArcRb::Leaf);
                let ArcRb::Node(ref mut r_arc) = r_tree else {
                    unreachable!();
                };
                let r_node = Arc::make_mut(r_arc);
                let mut rl_tree = std::mem::replace(&mut r_node.left, ArcRb::Leaf);
                let ArcRb::Node(ref mut rl_arc) = rl_tree else {
                    unreachable!();
                };
                let rl_node = Arc::make_mut(rl_arc);
                let b_tree = std::mem::replace(&mut rl_node.left, ArcRb::Leaf);
                let c_tree = std::mem::replace(&mut rl_node.right, ArcRb::Leaf);
                let y = rl_node.key;
                z_node.right = b_tree;
                r_node.color = Color::Black;
                r_node.left = c_tree;
                let z_tree = std::mem::replace(tree, ArcRb::Leaf);
                *tree = ArcRb::Node(Arc::new(ArcRbNode {
                    color: Color::Red,
                    left: z_tree,
                    key: y,
                    right: r_tree,
                }));
                return;
            }
            if rr_red {
                // Case 4 (RR)
                let z_node = Arc::make_mut(root_arc);
                let mut r_tree = std::mem::replace(&mut z_node.right, ArcRb::Leaf);
                let ArcRb::Node(ref mut r_arc) = r_tree else {
                    unreachable!();
                };
                let r_node = Arc::make_mut(r_arc);
                let b_tree = std::mem::replace(&mut r_node.left, ArcRb::Leaf);
                let mut rr_tree = std::mem::replace(&mut r_node.right, ArcRb::Leaf);
                let y = r_node.key;
                z_node.right = b_tree;
                if let ArcRb::Node(ref mut rr_arc) = rr_tree {
                    Arc::make_mut(rr_arc).color = Color::Black;
                }
                let z_tree = std::mem::replace(tree, ArcRb::Leaf);
                *tree = ArcRb::Node(Arc::new(ArcRbNode {
                    color: Color::Red,
                    left: z_tree,
                    key: y,
                    right: rr_tree,
                }));
            }
        }
    }

    fn insert_inner(&mut self, x: i64) {
        match self {
            ArcRb::Leaf => {
                *self = ArcRb::Node(Arc::new(ArcRbNode {
                    color: Color::Red,
                    left: ArcRb::Leaf,
                    key: x,
                    right: ArcRb::Leaf,
                }));
            }
            ArcRb::Node(arc) => {
                let n = Arc::make_mut(arc);
                if x < n.key {
                    n.left.insert_inner(x);
                    Self::balance_in_place(self);
                } else if x > n.key {
                    n.right.insert_inner(x);
                    Self::balance_in_place(self);
                }
            }
        }
    }

    fn insert(&mut self, x: i64) {
        self.insert_inner(x);
        if let ArcRb::Node(arc) = self {
            Arc::make_mut(arc).color = Color::Black;
        }
    }

    fn verify_and_collect(&self, out: &mut Vec<i64>) -> usize {
        match self {
            ArcRb::Leaf => 1,
            ArcRb::Node(n) => {
                if n.color == Color::Red {
                    assert!(!n.left.is_red(), "ArcRb red-red left violation");
                    assert!(!n.right.is_red(), "ArcRb red-red right violation");
                }
                let bh_l = n.left.verify_and_collect(out);
                out.push(n.key);
                let bh_r = n.right.verify_and_collect(out);
                assert_eq!(bh_l, bh_r, "ArcRb black-height mismatch");
                bh_l + usize::from(n.color == Color::Black)
            }
        }
    }

    fn bytes_per_node() -> usize {
        // ArcInner = strong (AtomicUsize) + weak (AtomicUsize) + ArcRbNode
        2 * size_of::<usize>() + size_of::<ArcRbNode>()
    }
}

// --- 3C. Core-QME Perceus FBIP `unique` Arena Reuse (Exact Okasaki 4-Case Balance) ---

#[derive(Clone, Copy)]
struct ArenaRbNode {
    key: i64,
    left: i32,
    right: i32,
    color: Color,
}

/// Core-QME lowered Perceus FBIP Red-Black Tree.
/// Mutates uniquely-owned node slots in-place during all 4 Okasaki rotations with
/// ZERO atomic refcounts and ZERO per-rotation heap allocations!
struct ArenaRbTree {
    nodes: Vec<ArenaRbNode>,
    root: i32,
}

impl ArenaRbTree {
    fn with_capacity(cap: usize) -> Self {
        Self {
            nodes: Vec::with_capacity(cap),
            root: NONE_IDX,
        }
    }

    #[inline]
    fn is_red(&self, idx: i32) -> bool {
        idx != NONE_IDX && self.nodes[idx as usize].color == Color::Red
    }

    /// Exact Okasaki 4-case balance reusing the 3 uniquely-owned node slots in-place!
    #[inline]
    fn balance(&mut self, z: i32) -> i32 {
        let zu = z as usize;
        if self.nodes[zu].color != Color::Black {
            return z;
        }

        let l = self.nodes[zu].left;
        if self.is_red(l) {
            let lu = l as usize;
            let ll = self.nodes[lu].left;
            if self.is_red(ll) {
                // Case 1 (LL): reuse `ll` (Black), `z` (Black), `l` (Red root)
                let c = self.nodes[lu].right;
                self.nodes[ll as usize].color = Color::Black;
                self.nodes[zu].left = c;
                self.nodes[lu].right = z;
                return l;
            }
            let lr = self.nodes[lu].right;
            if self.is_red(lr) {
                // Case 2 (LR): reuse `l` (Black), `z` (Black), `lr` (Red root)
                let lru = lr as usize;
                let b = self.nodes[lru].left;
                let c = self.nodes[lru].right;
                self.nodes[lu].color = Color::Black;
                self.nodes[lu].right = b;
                self.nodes[zu].left = c;
                self.nodes[lru].left = l;
                self.nodes[lru].right = z;
                return lr;
            }
        }

        let r = self.nodes[zu].right;
        if self.is_red(r) {
            let ru = r as usize;
            let rl = self.nodes[ru].left;
            if self.is_red(rl) {
                // Case 3 (RL): reuse `z` (Black), `r` (Black), `rl` (Red root)
                let rlu = rl as usize;
                let b = self.nodes[rlu].left;
                let c = self.nodes[rlu].right;
                self.nodes[zu].right = b;
                self.nodes[ru].color = Color::Black;
                self.nodes[ru].left = c;
                self.nodes[rlu].left = z;
                self.nodes[rlu].right = r;
                return rl;
            }
            let rr = self.nodes[ru].right;
            if self.is_red(rr) {
                // Case 4 (RR): reuse `z` (Black), `rr` (Black), `r` (Red root)
                let b = self.nodes[ru].left;
                self.nodes[zu].right = b;
                self.nodes[rr as usize].color = Color::Black;
                self.nodes[ru].left = z;
                return r;
            }
        }

        z
    }

    fn insert_inner(&mut self, cur: i32, x: i64) -> i32 {
        if cur == NONE_IDX {
            let idx = self.nodes.len() as i32;
            self.nodes.push(ArenaRbNode {
                key: x,
                left: NONE_IDX,
                right: NONE_IDX,
                color: Color::Red,
            });
            return idx;
        }
        let cu = cur as usize;
        let k = self.nodes[cu].key;
        if x < k {
            let l = self.nodes[cu].left;
            let new_l = self.insert_inner(l, x);
            self.nodes[cu].left = new_l;
            self.balance(cur)
        } else if x > k {
            let r = self.nodes[cu].right;
            let new_r = self.insert_inner(r, x);
            self.nodes[cu].right = new_r;
            self.balance(cur)
        } else {
            cur
        }
    }

    #[inline]
    fn insert(&mut self, x: i64) {
        let r = self.insert_inner(self.root, x);
        if r != NONE_IDX {
            self.nodes[r as usize].color = Color::Black;
        }
        self.root = r;
    }

    fn verify_and_collect(&self, cur: i32, out: &mut Vec<i64>) -> usize {
        if cur == NONE_IDX {
            return 1;
        }
        let n = self.nodes[cur as usize];
        if n.color == Color::Red {
            assert!(!self.is_red(n.left), "ArenaRb red-red left violation");
            assert!(!self.is_red(n.right), "ArenaRb red-red right violation");
        }
        let bh_l = self.verify_and_collect(n.left, out);
        out.push(n.key);
        let bh_r = self.verify_and_collect(n.right, out);
        assert_eq!(bh_l, bh_r, "ArenaRb black-height mismatch");
        bh_l + usize::from(n.color == Color::Black)
    }

    fn bytes_per_node() -> usize {
        size_of::<ArenaRbNode>()
    }
}

fn vec_checksum(xs: &[i64]) -> u64 {
    let mut acc = 0u64;
    for &x in xs {
        acc = mix_checksum(acc, x);
    }
    acc
}

fn bench_3_rbtree_fbip_reuse() {
    #[cfg(not(debug_assertions))]
    let (n, repeats) = (32_768usize, 8usize);
    #[cfg(debug_assertions)]
    let (n, repeats) = (2_048usize, 1usize);

    let mut rng = XorShift64Star::new(0x3333_4444_5555_6666);
    let mut keys = Vec::with_capacity(n);
    // ~95% distinct random keys, ~5% duplicates to exercise duplicate-key path too.
    let key_domain = (n as u64) * 10;
    for _ in 0..n {
        keys.push((rng.next_u64() % key_domain) as i64);
    }

    // 1. std::BTreeSet<i64>
    let mut bt_ref = Vec::new();
    let t0 = Instant::now();
    for r in 0..repeats {
        let mut set = BTreeSet::new();
        for &k in &keys {
            set.insert(black_box(k));
        }
        if r == 0 {
            bt_ref = set.iter().copied().collect();
        }
        black_box(set.len());
    }
    let dt_bt = t0.elapsed();

    // 2. Box<RbBoxNode> functional Okasaki
    let mut box_out = Vec::new();
    let t0 = Instant::now();
    for r in 0..repeats {
        let mut tree = BoxRb::Leaf;
        for &k in &keys {
            tree = tree.insert(black_box(k));
        }
        if r == 0 {
            tree.verify_and_collect(&mut box_out);
        }
        black_box(&tree);
    }
    let dt_box = t0.elapsed();

    // 3. Arc<ArcRbNode> persistent CoW (`Arc::make_mut`)
    let mut arc_out = Vec::new();
    let t0 = Instant::now();
    for r in 0..repeats {
        let mut tree = ArcRb::Leaf;
        for &k in &keys {
            tree.insert(black_box(k));
        }
        if r == 0 {
            tree.verify_and_collect(&mut arc_out);
        }
        black_box(&tree);
    }
    let dt_arc = t0.elapsed();

    // 4. Core-QME Perceus FBIP `unique` Arena Reuse
    let mut ar_out = Vec::new();
    let t0 = Instant::now();
    for r in 0..repeats {
        let mut tree = ArenaRbTree::with_capacity(n);
        for &k in &keys {
            tree.insert(black_box(k));
        }
        if r == 0 {
            tree.verify_and_collect(tree.root, &mut ar_out);
        }
        black_box(tree.nodes.len());
    }
    let dt_ar = t0.elapsed();

    // Strict equivalence & sorted in-order checksum verification!
    let card = bt_ref.len();
    let chk_bt = vec_checksum(&bt_ref);
    assert_eq!(box_out.len(), card, "BoxRb cardinality mismatch");
    assert_eq!(vec_checksum(&box_out), chk_bt, "BoxRb checksum mismatch");
    assert_eq!(arc_out.len(), card, "ArcRb cardinality mismatch");
    assert_eq!(vec_checksum(&arc_out), chk_bt, "ArcRb checksum mismatch");
    assert_eq!(ar_out.len(), card, "ArenaRb cardinality mismatch");
    assert_eq!(vec_checksum(&ar_out), chk_bt, "ArenaRb checksum mismatch");

    let total_ops = n * repeats;
    let ms_bt = dt_bt.as_secs_f64() * 1e3 / (repeats as f64);
    let ms_box = dt_box.as_secs_f64() * 1e3 / (repeats as f64);
    let ms_arc = dt_arc.as_secs_f64() * 1e3 / (repeats as f64);
    let ms_ar = dt_ar.as_secs_f64() * 1e3 / (repeats as f64);

    let ns_bt = ns_per_op(dt_bt, total_ops);
    let ns_box = ns_per_op(dt_box, total_ops);
    let ns_arc = ns_per_op(dt_arc, total_ops);
    let ns_ar = ns_per_op(dt_ar, total_ops);

    let bpn_bt = (estimate_btreeset_bytes::<i64>(card) as f64) / (card as f64);
    let bpn_box = size_of::<BoxRbNode>() as f64;
    let bpn_arc = ArcRb::bytes_per_node() as f64;
    let bpn_ar = ArenaRbTree::bytes_per_node() as f64;

    println!(
        "\n--- Bench 3: Red-Black Tree Insert/Balance (N = {n} inserts, unique = {card}, repeats = {repeats}, checksum = {chk_bt:#018x}) ---"
    );
    println!(
        "| {:<36} | {:>9} | {:>10} | {:>9} | {:>9} | {:>10} |",
        "Implementation", "ms/build", "ns/insert", "vs Box", "vs Arc", "Bytes/node"
    );
    println!(
        "|{:-<38}|{:-<11}|{:-<12}|{:-<11}|{:-<11}|{:-<12}|",
        "", "", "", "", "", ""
    );
    let rows = [
        ("std::BTreeSet<i64>", ms_bt, ns_bt, bpn_bt, true),
        ("Box<RbNode> Okasaki functional", ms_box, ns_box, bpn_box, false),
        ("Arc<RbNode> CoW (Arc::make_mut)", ms_arc, ns_arc, bpn_arc, false),
        ("Core-QME Perceus FBIP Arena Reuse", ms_ar, ns_ar, bpn_ar, false),
    ];
    for (name, ms, ns, bpn, est) in rows {
        let suffix = if est { "*" } else { " " };
        println!(
            "| {:<36} | {:>9.2} | {:>10.2} | {:>8.2}x | {:>8.2}x | {:>9.1}{} |",
            name,
            ms,
            ns,
            ns_box / ns,
            ns_arc / ns,
            bpn,
            suffix
        );
    }
    println!(
        "  (*std::BTreeSet bytes/key is estimated from B=6 node layout; Box/Arc exclude malloc headers)"
    );
}

// ============================================================================
// SUITE 4: Adaptive 3-Container Roaring Bitmap vs Rust `BTreeSet<u16>`
// ============================================================================

const BITMAP_WORDS: usize = 1024;
const MAX_ARRAY_CARD: usize = 4096;

#[derive(Clone)]
enum RoaringChunk {
    Array(Vec<u16>),
    Bitmap {
        card: u32,
        words: Box<[u64; BITMAP_WORDS]>,
    },
    Run(Vec<(u16, u16)>), // sorted disjoint non-adjacent inclusive runs (start, end)
}

impl RoaringChunk {
    fn from_sorted_array(elems: Vec<u16>) -> Self {
        if elems.len() <= MAX_ARRAY_CARD {
            Self::Array(elems)
        } else {
            let mut words = Box::new([0u64; BITMAP_WORDS]);
            for &x in &elems {
                words[(x >> 6) as usize] |= 1u64 << (x & 63);
            }
            Self::Bitmap {
                card: elems.len() as u32,
                words,
            }
        }
    }

    fn from_runs(runs: Vec<(u16, u16)>) -> Self {
        Self::Run(runs)
    }

    #[inline]
    fn cardinality(&self) -> usize {
        match self {
            Self::Array(v) => v.len(),
            Self::Bitmap { card, .. } => *card as usize,
            Self::Run(runs) => runs
                .iter()
                .map(|&(s, e)| usize::from(e) - usize::from(s) + 1)
                .sum(),
        }
    }

    fn memory_bytes(&self) -> usize {
        size_of::<Self>()
            + match self {
                Self::Array(v) => v.len() * size_of::<u16>(),
                Self::Bitmap { .. } => BITMAP_WORDS * size_of::<u64>(),
                Self::Run(r) => r.len() * size_of::<(u16, u16)>(),
            }
    }

    fn to_vec(&self) -> Vec<u16> {
        let mut out = Vec::with_capacity(self.cardinality());
        match self {
            Self::Array(v) => out.extend_from_slice(v),
            Self::Bitmap { words, .. } => {
                for (wi, &word) in words.iter().enumerate() {
                    let mut w = word;
                    let base = (wi * 64) as u16;
                    while w != 0 {
                        let tz = w.trailing_zeros() as u16;
                        out.push(base + tz);
                        w &= w - 1;
                    }
                }
            }
            Self::Run(runs) => {
                for &(s, e) in runs {
                    for x in s..=e {
                        out.push(x);
                    }
                }
            }
        }
        out
    }

    fn and(a: &Self, b: &Self) -> Self {
        match (a, b) {
            (Self::Array(va), Self::Array(vb)) => {
                let mut out = Vec::with_capacity(va.len().min(vb.len()));
                let (mut i, mut j) = (0usize, 0usize);
                while i < va.len() && j < vb.len() {
                    let xa = va[i];
                    let xb = vb[j];
                    if xa == xb {
                        out.push(xa);
                    }
                    i += usize::from(xa <= xb);
                    j += usize::from(xb <= xa);
                }
                Self::Array(out)
            }
            (Self::Bitmap { words: wa, .. }, Self::Bitmap { words: wb, .. }) => {
                let mut words = Box::new([0u64; BITMAP_WORDS]);
                let mut card = 0u32;
                for i in 0..BITMAP_WORDS {
                    let w = wa[i] & wb[i];
                    words[i] = w;
                    card += w.count_ones();
                }
                if (card as usize) <= MAX_ARRAY_CARD {
                    let mut arr = Vec::with_capacity(card as usize);
                    for (wi, &word) in words.iter().enumerate() {
                        let mut w = word;
                        let base = (wi * 64) as u16;
                        while w != 0 {
                            let tz = w.trailing_zeros() as u16;
                            arr.push(base + tz);
                            w &= w - 1;
                        }
                    }
                    Self::Array(arr)
                } else {
                    Self::Bitmap { card, words }
                }
            }
            (Self::Run(ra), Self::Run(rb)) => {
                let mut out = Vec::with_capacity(ra.len() + rb.len());
                let (mut i, mut j) = (0usize, 0usize);
                while i < ra.len() && j < rb.len() {
                    let (sa, ea) = ra[i];
                    let (sb, eb) = rb[j];
                    let lo = sa.max(sb);
                    let hi = ea.min(eb);
                    if lo <= hi {
                        out.push((lo, hi));
                    }
                    if ea < eb {
                        i += 1;
                    } else {
                        j += 1;
                    }
                }
                Self::Run(out)
            }
            // Fallback for mixed container pairs (exact via bitmap or array)
            _ => {
                let va = a.to_vec();
                let vb = b.to_vec();
                Self::and(&Self::Array(va), &Self::Array(vb))
            }
        }
    }

    fn or(a: &Self, b: &Self) -> Self {
        match (a, b) {
            (Self::Array(va), Self::Array(vb)) => {
                let mut out = Vec::with_capacity(va.len() + vb.len());
                let (mut i, mut j) = (0usize, 0usize);
                while i < va.len() && j < vb.len() {
                    let xa = va[i];
                    let xb = vb[j];
                    if xa == xb {
                        out.push(xa);
                        i += 1;
                        j += 1;
                    } else if xa < xb {
                        out.push(xa);
                        i += 1;
                    } else {
                        out.push(xb);
                        j += 1;
                    }
                }
                out.extend_from_slice(&va[i..]);
                out.extend_from_slice(&vb[j..]);
                Self::from_sorted_array(out)
            }
            (Self::Bitmap { words: wa, .. }, Self::Bitmap { words: wb, .. }) => {
                let mut words = Box::new([0u64; BITMAP_WORDS]);
                let mut card = 0u32;
                for i in 0..BITMAP_WORDS {
                    let w = wa[i] | wb[i];
                    words[i] = w;
                    card += w.count_ones();
                }
                Self::Bitmap { card, words }
            }
            (Self::Run(ra), Self::Run(rb)) => {
                let mut out: Vec<(u16, u16)> = Vec::with_capacity(ra.len() + rb.len());
                let (mut i, mut j) = (0usize, 0usize);
                let mut push_run = |s: u16, e: u16| {
                    if let Some(last) = out.last_mut()
                        && u32::from(s) <= u32::from(last.1) + 1
                    {
                        if e > last.1 {
                            last.1 = e;
                        }
                        return;
                    }
                    out.push((s, e));
                };
                while i < ra.len() && j < rb.len() {
                    if ra[i].0 <= rb[j].0 {
                        push_run(ra[i].0, ra[i].1);
                        i += 1;
                    } else {
                        push_run(rb[j].0, rb[j].1);
                        j += 1;
                    }
                }
                while i < ra.len() {
                    push_run(ra[i].0, ra[i].1);
                    i += 1;
                }
                while j < rb.len() {
                    push_run(rb[j].0, rb[j].1);
                    j += 1;
                }
                Self::Run(out)
            }
            _ => {
                let va = a.to_vec();
                let vb = b.to_vec();
                Self::or(&Self::Array(va), &Self::Array(vb))
            }
        }
    }
}

fn sample_distinct_u16(rng: &mut XorShift64Star, count: usize) -> Vec<u16> {
    let mut set = BTreeSet::new();
    while set.len() < count {
        set.insert((rng.next_u64() & 0xffff) as u16);
    }
    set.into_iter().collect()
}

fn bench_4_profile(label: &str, a_roar: &RoaringChunk, b_roar: &RoaringChunk, iters: usize) {
    let a_bt: BTreeSet<u16> = a_roar.to_vec().into_iter().collect();
    let b_bt: BTreeSet<u16> = b_roar.to_vec().into_iter().collect();

    // Exact element-for-element pre-check
    let ref_and: Vec<u16> = a_bt.intersection(&b_bt).copied().collect();
    let ref_or: Vec<u16> = a_bt.union(&b_bt).copied().collect();
    assert_eq!(
        RoaringChunk::and(a_roar, b_roar).to_vec(),
        ref_and,
        "{label}: AND mismatch"
    );
    assert_eq!(
        RoaringChunk::or(a_roar, b_roar).to_vec(),
        ref_or,
        "{label}: OR mismatch"
    );

    // 1. BTreeSet<u16> AND
    let t0 = Instant::now();
    let mut sum_bt_and = 0usize;
    for _ in 0..iters {
        let res: BTreeSet<u16> = black_box(&a_bt)
            .intersection(black_box(&b_bt))
            .copied()
            .collect();
        sum_bt_and += res.len();
    }
    let dt_bt_and = t0.elapsed();
    black_box(sum_bt_and);

    // 2. Core-QME Roaring AND
    let t0 = Instant::now();
    let mut sum_r_and = 0usize;
    for _ in 0..iters {
        let res = RoaringChunk::and(black_box(a_roar), black_box(b_roar));
        sum_r_and += res.cardinality();
    }
    let dt_r_and = t0.elapsed();
    black_box(sum_r_and);

    // 3. BTreeSet<u16> OR
    let t0 = Instant::now();
    let mut sum_bt_or = 0usize;
    for _ in 0..iters {
        let res: BTreeSet<u16> = black_box(&a_bt).union(black_box(&b_bt)).copied().collect();
        sum_bt_or += res.len();
    }
    let dt_bt_or = t0.elapsed();
    black_box(sum_bt_or);

    // 4. Core-QME Roaring OR
    let t0 = Instant::now();
    let mut sum_r_or = 0usize;
    for _ in 0..iters {
        let res = RoaringChunk::or(black_box(a_roar), black_box(b_roar));
        sum_r_or += res.cardinality();
    }
    let dt_r_or = t0.elapsed();
    black_box(sum_r_or);

    assert_eq!(sum_r_and, sum_bt_and, "{label}: AND total card mismatch");
    assert_eq!(sum_r_or, sum_bt_or, "{label}: OR total card mismatch");

    let ns_bt_and = ns_per_op(dt_bt_and, iters);
    let ns_r_and = ns_per_op(dt_r_and, iters);
    let ns_bt_or = ns_per_op(dt_bt_or, iters);
    let ns_r_or = ns_per_op(dt_r_or, iters);

    let mem_bt = estimate_btreeset_bytes::<u16>(a_bt.len());
    let mem_r = a_roar.memory_bytes();

    println!(
        "| {:<24} | {:>10.1} | {:>10.1} | {:>8.1}x | {:>10.1} | {:>10.1} | {:>8.1}x | {:>7}B vs {:>5}B ({:>5.1}x) |",
        label,
        ns_bt_and,
        ns_r_and,
        ns_bt_and / ns_r_and,
        ns_bt_or,
        ns_r_or,
        ns_bt_or / ns_r_or,
        mem_bt,
        mem_r,
        (mem_bt as f64) / (mem_r as f64)
    );
}

fn bench_4_roaring_bitmap_adaptive() {
    #[cfg(not(debug_assertions))]
    let iters = 1_000usize;
    #[cfg(debug_assertions)]
    let iters = 40usize;

    let mut rng = XorShift64Star::new(0x4444_5555_6666_7777);

    // Profile 1: Sparse (200 elems each, ~100 shared -> ArrayContainer)
    let shared_sparse = sample_distinct_u16(&mut rng, 100);
    let mut sparse_a_set: BTreeSet<u16> = shared_sparse.iter().copied().collect();
    let mut sparse_b_set: BTreeSet<u16> = shared_sparse.iter().copied().collect();
    while sparse_a_set.len() < 200 {
        sparse_a_set.insert((rng.next_u64() & 0xffff) as u16);
    }
    while sparse_b_set.len() < 200 {
        sparse_b_set.insert((rng.next_u64() & 0xffff) as u16);
    }
    let sparse_a = RoaringChunk::from_sorted_array(sparse_a_set.into_iter().collect());
    let sparse_b = RoaringChunk::from_sorted_array(sparse_b_set.into_iter().collect());

    // Profile 2: Dense (20,000 elems each -> BitmapContainer)
    let dense_a = RoaringChunk::from_sorted_array(sample_distinct_u16(&mut rng, 20_000));
    let dense_b = RoaringChunk::from_sorted_array(sample_distinct_u16(&mut rng, 20_000));

    // Profile 3: Run (10 disjoint intervals each, 2,000 elems/interval = 20,000 elems -> RunContainer)
    let runs_a: Vec<(u16, u16)> = (0..10u16)
        .map(|i| {
            let start = i * 6_400 + 200;
            (start, start + 1_999)
        })
        .collect();
    let runs_b: Vec<(u16, u16)> = (0..10u16)
        .map(|i| {
            let start = i * 6_400 + 1_200;
            (start, start + 1_999)
        })
        .collect();
    let run_a = RoaringChunk::from_runs(runs_a);
    let run_b = RoaringChunk::from_runs(runs_b);

    println!(
        "\n--- Bench 4: Adaptive Roaring Bitmap vs BTreeSet<u16> ({iters} AND & {iters} OR ops per 65,536-bit chunk) ---"
    );
    println!(
        "| {:<24} | {:>10} | {:>10} | {:>9} | {:>10} | {:>10} | {:>9} | {:<28} |",
        "Chunk Profile",
        "BT AND ns",
        "Roar AND",
        "AND Spdup",
        "BT OR ns",
        "Roar OR",
        "OR Spdup",
        "Mem (BT* vs Roar)"
    );
    println!(
        "|{:-<26}|{:-<12}|{:-<12}|{:-<11}|{:-<12}|{:-<12}|{:-<11}|{:-<30}|",
        "", "", "", "", "", "", "", ""
    );

    bench_4_profile("Sparse 200 (Array)", &sparse_a, &sparse_b, iters);
    bench_4_profile("Dense 20,000 (Bitmap)", &dense_a, &dense_b, iters);
    bench_4_profile("Run 10x2,000 (Run)", &run_a, &run_b, iters);
    println!("  (*BTreeSet<u16> footprint is estimated from std B=6 node layout)");
}

// ============================================================================
// Unified Sequential Runner (Zero Cross-Test CPU Contention & Clean Tables)
// ============================================================================

#[test]
fn run_all_tree_perf_benchmarks() {
    let suite_start = Instant::now();
    let mode = if cfg!(debug_assertions) {
        "DEBUG (smoke)"
    } else {
        "RELEASE (full)"
    };
    println!("================================================================================");
    println!("Core-QME Pure-Rust Data-Structure Performance & Memory Benchmark Suite [{mode}]");
    println!("================================================================================");

    bench_1_static_ordered_lookup();
    bench_2_splay_tree_parent_ptrs();
    bench_3_rbtree_fbip_reuse();
    bench_4_roaring_bitmap_adaptive();

    println!(
        "\n================================================================================"
    );
    println!(
        "Total wall-clock time: {:.3} s [{mode}]",
        suite_start.elapsed().as_secs_f64()
    );
    println!(
        "================================================================================"
    );
}
