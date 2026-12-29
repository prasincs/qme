//! Core-QME `compile-scale` Incremental Benchmark (`qme-salsa` / `salsa 0.29.0`)
//!
//! Mirrors `anomalyco/blood-benchmarks/benches/compile-scale` (50-module workspace) and
//! Core-QME's frozen Gate 3 target (`benchmarks/frozen/benchmark_targets.toml`):
//!   - `prototype_loc_scale = 100_000`
//!   - `incremental_check_latency_ms_max = 250`
//!   - `spurious_widget_reloads_max = 0`
//!
//! In `--release`, runs BOTH:
//!   1. **100,000 LOC** (50 modules x 2,000 LOC = 10,000 `.qme` functions) — Gate 3 target
//!   2. **1,000,000 LOC** (50 modules x 20,000 LOC = 100,000 `.qme` functions) — Blood 1.045M LOC comparison
//!
//! In debug builds (`cargo test --workspace`), runs a fast 3,000 LOC smoke scale.

#![forbid(unsafe_code)]

use qme_salsa::QmeSalsaDb;
use std::fmt::Write;
use std::hint::black_box;
use std::time::Instant;

const NUM_MODULES: usize = 50;

/// Generates a valid `.qme` module with `fns_per_module` 10-line functions (10 LOC each).
fn generate_module_source(mod_idx: usize, fns_per_module: usize, tweak_fn: Option<(usize, i64)>) -> String {
    let mut out = String::with_capacity(fns_per_module * 260);
    for f in 0..fns_per_module {
        let salt: i64 = match tweak_fn {
            Some((target, v)) if target == f => v,
            _ => ((mod_idx * 31 + f * 17) % 97 + 1) as i64,
        };
        // Exactly 10 lines per function: includes `unique Array`, loop, `obs` probe, and return.
        let _ = writeln!(out, "fn m{mod_idx:02}_f{f:04}(x: Int, y: Int) -> Int {{");
        let _ = writeln!(out, "  let mut acc: Int = x + {salt};");
        let _ = writeln!(out, "  let mut buf: unique Array<Int, 4> = Array::fill(4, y);");
        let _ = writeln!(out, "  for i in 0..4 {{");
        let _ = writeln!(out, "    buf = buf.set_inplace(i, buf[i] + acc);");
        let _ = writeln!(out, "    acc = acc + i;");
        let _ = writeln!(out, "  }}");
        let _ = writeln!(out, "  obs {{ #probe(acc, buf); }}");
        let _ = writeln!(out, "  return acc + buf[0];");
        let _ = writeln!(out, "}}");
    }
    out
}

fn median_ms(mut samples: Vec<f64>) -> f64 {
    samples.sort_by(|a, b| a.total_cmp(b));
    let mid = samples.len() / 2;
    if samples.len() % 2 == 1 {
        samples[mid]
    } else {
        (samples[mid - 1] + samples[mid]) / 2.0
    }
}

fn total_check_recomputes(db: &QmeSalsaDb, modules: &[String]) -> u64 {
    let stats = db.stats();
    modules
        .iter()
        .map(|m| stats.total_check_count_for_module(m))
        .sum()
}

fn total_infotree_recomputes(db: &QmeSalsaDb, modules: &[String]) -> u64 {
    let stats = db.stats();
    modules
        .iter()
        .map(|m| stats.total_infotree_count_for_module(m))
        .sum()
}

fn check_all_modules(db: &QmeSalsaDb, modules: &[String]) -> usize {
    let mut total_defs = 0usize;
    for m in modules {
        let rep = db.check_module_arc(m).expect("module check");
        assert!(rep.is_ok(), "unexpected diagnostic in {m}: {:?}", rep.diagnostics);
        let tree = db.module_info_tree_arc(m).expect("module info tree");
        total_defs += tree.definition_order.len();
    }
    black_box(total_defs)
}

struct ScaleReport {
    total_loc: usize,
    total_fns: usize,
    cold_ms: f64,
    leaf_edit_ms: f64,
    leaf_recomputes: u64,
    mid_edit_ms: f64,
    mid_recomputes: u64,
    comment_edit_ms: f64,
    comment_recomputes: u64,
    noop_ms: f64,
    noop_recomputes: u64,
}

fn run_compile_scale(fns_per_module: usize, trials: usize) -> ScaleReport {
    let modules: Vec<String> = (0..NUM_MODULES).map(|i| format!("pkg_{i:02}.qme")).collect();
    let mut sources: Vec<String> = Vec::with_capacity(NUM_MODULES);
    let mut total_loc = 0usize;
    for i in 0..NUM_MODULES {
        let src = generate_module_source(i, fns_per_module, None);
        total_loc += src.lines().count();
        sources.push(src);
    }
    let total_fns = NUM_MODULES * fns_per_module;

    // 1. Cold full workspace index + check + InfoTree
    let t_cold = Instant::now();
    let mut db = QmeSalsaDb::new();
    for (m, src) in modules.iter().zip(sources.iter()) {
        db.set_module_source(m, src.clone());
    }
    let checked_defs = check_all_modules(&db, &modules);
    let cold_ms = t_cold.elapsed().as_secs_f64() * 1000.0;
    assert_eq!(checked_defs, total_fns);
    assert_eq!(total_check_recomputes(&db, &modules), total_fns as u64);

    // 2. Warm leaf body edit (`pkg_49.qme`, single function edited)
    let mut leaf_times = Vec::with_capacity(trials);
    let mut leaf_recomputes = 0u64;
    for t in 0..trials {
        let before_chk = total_check_recomputes(&db, &modules);
        let before_it = total_infotree_recomputes(&db, &modules);
        let edited = generate_module_source(49, fns_per_module, Some((fns_per_module - 1, 500 + t as i64)));

        let start = Instant::now();
        db.set_module_source(&modules[49], edited);
        let _ = check_all_modules(&db, &modules);
        leaf_times.push(start.elapsed().as_secs_f64() * 1000.0);

        let d_chk = total_check_recomputes(&db, &modules) - before_chk;
        let d_it = total_infotree_recomputes(&db, &modules) - before_it;
        assert_eq!(d_chk, 1, "leaf body edit must recompute ONLY 1 def (got {d_chk})");
        assert_eq!(d_it, 1, "leaf body edit must rebuild ONLY 1 InfoTree node (got {d_it})");
        leaf_recomputes = d_chk;
    }

    // 3. Warm mid-chain body edit (`pkg_25.qme`, single function edited)
    let mut mid_times = Vec::with_capacity(trials);
    let mut mid_recomputes = 0u64;
    for t in 0..trials {
        let before_chk = total_check_recomputes(&db, &modules);
        let before_it = total_infotree_recomputes(&db, &modules);
        let edited = generate_module_source(25, fns_per_module, Some((fns_per_module / 2, 900 + t as i64)));

        let start = Instant::now();
        db.set_module_source(&modules[25], edited);
        let _ = check_all_modules(&db, &modules);
        mid_times.push(start.elapsed().as_secs_f64() * 1000.0);

        let d_chk = total_check_recomputes(&db, &modules) - before_chk;
        let d_it = total_infotree_recomputes(&db, &modules) - before_it;
        assert_eq!(d_chk, 1, "mid body edit must recompute ONLY 1 def (got {d_chk})");
        assert_eq!(d_it, 1, "mid body edit must rebuild ONLY 1 InfoTree node (got {d_it})");
        mid_recomputes = d_chk;
    }

    // 4. Warm comment-only + line-shift edit (`pkg_25.qme`, 0 semantic changes!)
    let mut comment_times = Vec::with_capacity(trials);
    let mut comment_recomputes = 0u64;
    let base_mid = generate_module_source(25, fns_per_module, Some((fns_per_module / 2, 900 + (trials - 1) as i64)));
    for t in 0..trials {
        let before_chk = total_check_recomputes(&db, &modules);
        let before_it = total_infotree_recomputes(&db, &modules);
        let commented = format!("// Comment edit trial {t}\n// Shifting all spans down\n\n{base_mid}");

        let start = Instant::now();
        db.set_module_source(&modules[25], commented);
        let _ = check_all_modules(&db, &modules);
        comment_times.push(start.elapsed().as_secs_f64() * 1000.0);

        let d_chk = total_check_recomputes(&db, &modules) - before_chk;
        let d_it = total_infotree_recomputes(&db, &modules) - before_it;
        assert_eq!(d_chk, 0, "comment edit must cause 0 spurious checks (got {d_chk})");
        assert_eq!(d_it, 0, "comment edit must cause 0 spurious InfoTree reloads (got {d_it})");
        comment_recomputes = d_chk;
    }

    // 5. Warm no-op re-check across all 50 modules
    let mut noop_times = Vec::with_capacity(trials);
    let mut noop_recomputes = 0u64;
    for _ in 0..trials {
        let before_chk = total_check_recomputes(&db, &modules);
        let start = Instant::now();
        let _ = check_all_modules(&db, &modules);
        noop_times.push(start.elapsed().as_secs_f64() * 1000.0);
        let d_chk = total_check_recomputes(&db, &modules) - before_chk;
        assert_eq!(d_chk, 0);
        noop_recomputes = d_chk;
    }

    ScaleReport {
        total_loc,
        total_fns,
        cold_ms,
        leaf_edit_ms: median_ms(leaf_times),
        leaf_recomputes,
        mid_edit_ms: median_ms(mid_times),
        mid_recomputes,
        comment_edit_ms: median_ms(comment_times),
        comment_recomputes,
        noop_ms: median_ms(noop_times),
        noop_recomputes,
    }
}

#[test]
fn compile_scale_incremental_benchmark_vs_gate3_and_blood() {
    #[cfg(debug_assertions)]
    let configs: &[(&str, usize, usize)] = &[("DEBUG smoke (3,000 LOC)", 6, 2)];

    #[cfg(not(debug_assertions))]
    let configs: &[(&str, usize, usize)] = &[
        ("Gate 3 Scale (100,000 LOC)", 200, 5),
        ("Blood Scale  (1,000,000 LOC)", 2_000, 3),
    ];

    println!();
    println!("==========================================================================================");
    println!("Core-QME `qme-salsa` (salsa 0.29.0) `compile-scale` Benchmark (50-Module Workspace)");
    println!("==========================================================================================");
    println!(
        "| {:<28} | {:>9} | {:>10} | {:>10} | {:>10} | {:>9} | {:>8} |",
        "Scale", "Cold (ms)", "Leaf Edit", "Mid Edit", "Comment", "No-op", "Spurious"
    );
    println!(
        "|{:-<30}|{:-<11}|{:-<12}|{:-<12}|{:-<12}|{:-<11}|{:-<10}|",
        "", "", "", "", "", "", ""
    );

    for &(label, fns_per_mod, trials) in configs {
        let r = run_compile_scale(fns_per_mod, trials);
        println!(
            "| {:<28} | {:>7.2} ms | {:>7.2} ms | {:>7.2} ms | {:>7.2} ms | {:>6.2} ms | {:>8} |",
            format!("{label} ({}L/{}f)", r.total_loc, r.total_fns),
            r.cold_ms,
            r.leaf_edit_ms,
            r.mid_edit_ms,
            r.comment_edit_ms,
            r.noop_ms,
            r.comment_recomputes + r.noop_recomputes
        );
        assert_eq!(r.leaf_recomputes, 1);
        assert_eq!(r.mid_recomputes, 1);
        assert_eq!(r.comment_recomputes, 0);
        assert_eq!(r.noop_recomputes, 0);

        #[cfg(not(debug_assertions))]
        if r.total_loc == 100_000 {
            assert!(
                r.leaf_edit_ms < 250.0 && r.mid_edit_ms < 250.0,
                "Gate 3 incremental latency exceeded 250ms budget at 100k LOC: leaf={:.2}ms mid={:.2}ms",
                r.leaf_edit_ms,
                r.mid_edit_ms
            );
        }
    }

    println!("------------------------------------------------------------------------------------------");
    println!("Reference published baselines (`anomalyco/blood-benchmarks`, 1.045M LOC CLI process spawn):");
    println!("  Blood v0.0.17: leaf_edit = 77.84 ms | mid_edit = 80.53 ms | warm_noop_test = 46.71 ms");
    println!("  Cargo check  : leaf_edit = 541.2 ms | mid_edit = 7568 ms  | warm_noop_test = 14182 ms");
    println!("Honest caveat: Core-QME measures in-memory persistent `QmeSalsaDb` (LSP/daemon model,");
    println!("  no process-spawn/disk-reload overhead, no cross-module type-import graph yet).");
    println!("==========================================================================================");
}
