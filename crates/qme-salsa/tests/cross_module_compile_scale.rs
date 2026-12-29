//! M4 Track 2: True Cross-Module Import Graph & 2-Tier Signature/Body Early-Cutoff
//! `compile-scale` Benchmark (`qme-salsa` / `salsa 0.29.0`).
//!
//! Exercises REAL cross-module `// use <module_path>` dependency chains with public
//! `ModuleInterface` SHA-256 signature tables (strictly excluding function bodies):
//! - **Benchmark A (1,000,000 LOC in `--release`)**: Realistic 500-module × 2,000-LOC
//!   workspace (`pkg_000.qme -> pkg_001.qme -> ... -> pkg_499.qme`, 100,000 `.qme` functions).
//! - **Benchmark B (100,000 LOC in `--release`)**: Exact 50-package linear chain
//!   (`pkg_00.qme -> pkg_01.qme -> ... -> pkg_49.qme`, 10,000 `.qme` functions).
//! - Plus deterministic unit/contract tests verifying body-only early cutoff, arity/type/effect
//!   signature-break detection (`E-Arity-Mismatch`, `E-Type-Mismatch`,
//!   `E-CrossMod-SignatureMismatch`), and load-order independence.
//!
//! In debug builds (`#[cfg(debug_assertions)]`), scales down to 20 small modules so
//! `cargo test --workspace` stays fast while preserving full coverage.

#![forbid(unsafe_code)]

use qme_salsa::{QmeSalsaDb, parse_module_imports};
use std::fmt::Write;
use std::hint::black_box;
use std::time::Instant;

/// Generates a valid `.qme` module of EXACTLY `fns_per_module * 10` LOC with real
/// cross-module `// use` import chains (`pkg_{mod_idx - 1}` -> `pkg_{mod_idx}`).
fn generate_chained_module(
    mod_idx: usize,
    fns_per_module: usize,
    width: usize,
    tweak_body: Option<(usize, i64)>,
    break_fn0_arity: bool,
) -> String {
    let mut out = String::with_capacity(fns_per_module * 280);
    let prefix = format!("m{mod_idx:0width$}");

    if mod_idx > 0 {
        let prev_idx = mod_idx - 1;
        let _ = writeln!(out, "// use pkg_{prev_idx:0width$}.qme");
    }

    for f in 0..fns_per_module {
        let salt: i64 = match tweak_body {
            Some((target, v)) if target == f => v,
            _ => ((mod_idx * 31 + f * 17) % 97 + 1) as i64,
        };

        if f == 0 && mod_idx > 0 {
            let prev_idx = mod_idx - 1;
            let prev_fn = format!("m{prev_idx:0width$}_f0000");
            let sig = if break_fn0_arity {
                format!("fn {prefix}_f{f:04}(x: Int, y: Int, extra: Int) -> Int {{")
            } else {
                format!("fn {prefix}_f{f:04}(x: Int, y: Int) -> Int {{")
            };
            // 1 line `// use` header + 9 lines here = 10 LOC for `f == 0`.
            let _ = writeln!(out, "{sig}");
            let _ = writeln!(out, "  let mut acc: Int = {prev_fn}(x, y) + {salt};");
            let _ = writeln!(out, "  let mut buf: unique Array<Int, 4> = Array::fill(4, y);");
            let _ = writeln!(out, "  for i in 0..4 {{");
            let _ = writeln!(out, "    buf = buf.set_inplace(i, buf[i] + acc);");
            let _ = writeln!(out, "  }}");
            let _ = writeln!(out, "  obs {{ #probe(acc, buf); }}");
            let _ = writeln!(out, "  return acc + buf[0];");
            let _ = writeln!(out, "}}");
        } else {
            let sig = if f == 0 && break_fn0_arity {
                format!("fn {prefix}_f{f:04}(x: Int, y: Int, extra: Int) -> Int {{")
            } else {
                format!("fn {prefix}_f{f:04}(x: Int, y: Int) -> Int {{")
            };
            // Exactly 10 lines per function: includes `unique Array`, loop, `obs` probe, return.
            let _ = writeln!(out, "{sig}");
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

#[test]
fn parse_module_imports_handles_use_import_dedup_and_ignores_prose() {
    let src = "\
// use pkg_00.qme
// import pkg_01.qme;
// use core/channel.qme // inline comment
// use pkg_00.qme
// use this carefully for safety invariants
// import from upstream benchmark suite
fn main() -> Int { return 0; }
";
    let imports = parse_module_imports(src);
    assert_eq!(
        imports,
        vec![
            "pkg_00.qme".to_string(),
            "pkg_01.qme".to_string(),
            "core/channel.qme".to_string(),
        ]
    );
}

#[test]
fn cross_module_two_tier_early_cutoff_body_vs_signature_and_effects() {
    let mut db = QmeSalsaDb::new();

    let mod_a_v1 = "\
effect Yield : LinearOneShot {
  op yield() -> ()
}

fn a_compute(x: Int, y: Int) -> Int {
  return x + y + 1;
}

fn a_unused(x: Int) -> Int {
  return x * 2;
}
";
    let mod_b = "\
// use mod_a.qme

fn b_wrap(x: Int, y: Int) -> Int {
  let v: Int = a_compute(x, y);
  return v + 10;
}

fn b_independent(z: Int) -> Int {
  return z + 7;
}
";
    let mod_c = "\
// import mod_b.qme

fn c_call(x: Int, y: Int) -> Int {
  return b_wrap(x, y) + 100;
}
";
    let mod_d = "\
// use mod_c.qme

fn d_top(x: Int, y: Int) -> Int {
  return c_call(x, y) + 1000;
}
";

    db.set_module_source("mod_a.qme", mod_a_v1);
    db.set_module_source("mod_b.qme", mod_b);
    db.set_module_source("mod_c.qme", mod_c);
    db.set_module_source("mod_d.qme", mod_d);

    assert_eq!(db.module_imports("mod_b.qme"), vec!["mod_a.qme"]);
    assert_eq!(db.module_imports("mod_c.qme"), vec!["mod_b.qme"]);
    assert_eq!(db.module_importers("mod_a.qme"), vec!["mod_b.qme"]);
    assert_eq!(db.module_importers("mod_b.qme"), vec!["mod_c.qme"]);

    let cold = db.check_workspace_incremental();
    assert!(
        cold.is_ok(),
        "initial 4-module chain should pass: {:?}",
        cold.diagnostics_by_module
    );
    assert_eq!(cold.total_modules, 4);
    assert_eq!(cold.modules_ok, 4);
    assert_eq!(cold.modules_with_errors, 0);

    let iface_a_v1 = db
        .module_interface_hash("mod_a.qme")
        .expect("mod_a interface hash");
    let iface_b_v1 = db
        .module_interface_hash("mod_b.qme")
        .expect("mod_b interface hash");
    let iface_a_table = db.module_interface("mod_a.qme").expect("mod_a interface");
    assert!(iface_a_table.signatures.contains_key("a_compute"));
    assert!(iface_a_table.signatures.contains_key("a_unused"));
    assert!(iface_a_table.signatures.contains_key("Yield"));

    // 1. BODY-ONLY edit in `mod_a.qme` (signature unchanged!)
    //    -> `mod_a` interface hash MUST be unchanged!
    //    -> ONLY 1 def recomputed (`a_compute`), ZERO downstream modules (`mod_b`, `mod_c`, `mod_d`)!
    let mod_a_body_edit = mod_a_v1.replace("return x + y + 1;", "return x + y + 42;");
    db.set_module_source("mod_a.qme", mod_a_body_edit);

    let iface_a_after_body = db
        .module_interface_hash("mod_a.qme")
        .expect("mod_a interface hash after body edit");
    assert_eq!(
        iface_a_v1, iface_a_after_body,
        "body-only edit MUST NOT change ModuleInterface hash"
    );

    let after_body = db.check_workspace_incremental();
    assert!(after_body.is_ok());
    assert_eq!(after_body.defs_recomputed, 1);
    assert_eq!(after_body.modules_rechecked, 1);
    assert_eq!(after_body.rechecked_modules, vec!["mod_a.qme"]);

    // 2. ARITY SIGNATURE BREAK in `mod_a.qme` (`a_compute` gains a 3rd param)
    //    -> `mod_a` interface hash CHANGES
    //    -> `mod_b.qme` immediately catches `E-Arity-Mismatch`
    //    -> `mod_b`'s own signature is unchanged -> `mod_c` & `mod_d` NOT re-checked!
    let mod_a_arity_break = mod_a_v1.replace(
        "fn a_compute(x: Int, y: Int) -> Int {",
        "fn a_compute(x: Int, y: Int, z: Int) -> Int {",
    );
    db.set_module_source("mod_a.qme", mod_a_arity_break);

    let iface_a_after_arity = db
        .module_interface_hash("mod_a.qme")
        .expect("mod_a interface hash after arity break");
    assert_ne!(iface_a_v1, iface_a_after_arity);
    assert_eq!(
        db.module_interface_hash("mod_b.qme").as_ref(),
        Some(&iface_b_v1)
    );

    let after_arity = db.check_workspace_incremental();
    assert!(!after_arity.is_ok());
    assert_eq!(after_arity.modules_with_errors, 1);
    assert_eq!(
        after_arity.rechecked_modules,
        vec!["mod_a.qme", "mod_b.qme"]
    );
    // Only `a_compute` in mod_a + `b_wrap` in mod_b recomputed (`b_independent` hit Salsa memo!)
    assert_eq!(after_arity.defs_recomputed, 2);
    let mod_b_diags = after_arity
        .diagnostics_by_module
        .get("mod_b.qme")
        .expect("mod_b must report arity error");
    assert!(
        mod_b_diags.iter().any(|d| d.code == "E-Arity-Mismatch"),
        "expected E-Arity-Mismatch in mod_b, got: {mod_b_diags:?}"
    );

    // 3. RETURN-TYPE SIGNATURE BREAK in `mod_a.qme` (`Int` -> `Bool`)
    let mod_a_ret_break = "\
effect Yield : LinearOneShot {
  op yield() -> ()
}

fn a_compute(x: Int, y: Int) -> Bool {
  return x == y;
}

fn a_unused(x: Int) -> Int {
  return x * 2;
}
";
    db.set_module_source("mod_a.qme", mod_a_ret_break);
    let after_ret = db.check_workspace_incremental();
    assert!(!after_ret.is_ok());
    assert_eq!(after_ret.rechecked_modules, vec!["mod_a.qme", "mod_b.qme"]);
    let mod_b_ret_diags = after_ret
        .diagnostics_by_module
        .get("mod_b.qme")
        .expect("mod_b must report return-type mismatch");
    assert!(
        mod_b_ret_diags.iter().any(|d| d.code == "E-Type-Mismatch"),
        "expected E-Type-Mismatch in mod_b, got: {mod_b_ret_diags:?}"
    );

    // 4. EFFECT-ROW SIGNATURE BREAK in `mod_a.qme` (adds `! (Yield)`)
    let mod_a_eff_break = mod_a_v1.replace(
        "fn a_compute(x: Int, y: Int) -> Int {",
        "fn a_compute(x: Int, y: Int) -> Int ! (Yield) {",
    );
    db.set_module_source("mod_a.qme", mod_a_eff_break);
    let after_eff = db.check_workspace_incremental();
    assert!(!after_eff.is_ok());
    assert_eq!(after_eff.rechecked_modules, vec!["mod_a.qme", "mod_b.qme"]);
    let mod_b_eff_diags = after_eff
        .diagnostics_by_module
        .get("mod_b.qme")
        .expect("mod_b must report effect signature mismatch");
    assert!(
        mod_b_eff_diags
            .iter()
            .any(|d| d.code == "E-CrossMod-SignatureMismatch"),
        "expected E-CrossMod-SignatureMismatch in mod_b, got: {mod_b_eff_diags:?}"
    );

    // 5. Revert `mod_a.qme` back to v1 -> workspace recovers cleanly!
    db.set_module_source("mod_a.qme", mod_a_v1);
    let recovered = db.check_workspace_incremental();
    assert!(
        recovered.is_ok(),
        "reverted workspace should pass: {:?}",
        recovered.diagnostics_by_module
    );
    assert_eq!(recovered.rechecked_modules, vec!["mod_a.qme", "mod_b.qme"]);

    // 6. Warm no-op check -> 0 recomputes!
    let noop = db.check_workspace_incremental();
    assert!(noop.is_ok());
    assert_eq!(noop.defs_recomputed, 0);
    assert_eq!(noop.modules_rechecked, 0);
}

#[test]
fn reverse_load_order_resolves_cross_module_imports_identically() {
    let mut db = QmeSalsaDb::new();
    let num_mods = 6usize;
    let fns_per_mod = 4usize;

    // Load modules in REVERSE order (`pkg_05` down to `pkg_00`)!
    for i in (0..num_mods).rev() {
        let name = format!("pkg_{i:02}.qme");
        let src = generate_chained_module(i, fns_per_mod, 2, None, false);
        db.set_module_source(name, src);
    }

    let summary = db.check_workspace_incremental();
    assert!(
        summary.is_ok(),
        "reverse-loaded workspace must pass cleanly: {:?}",
        summary.diagnostics_by_module
    );
    assert_eq!(summary.total_modules, num_mods);
    assert_eq!(summary.total_definitions, num_mods * fns_per_mod);

    // Break arity in `pkg_02.qme` -> `pkg_03.qme` catches it immediately!
    let broken = generate_chained_module(2, fns_per_mod, 2, None, true);
    db.set_module_source("pkg_02.qme", broken);
    let after_break = db.check_workspace_incremental();
    assert!(!after_break.is_ok());
    assert_eq!(
        after_break.rechecked_modules,
        vec!["pkg_02.qme", "pkg_03.qme"]
    );
    assert!(
        after_break
            .diagnostics_by_module
            .get("pkg_03.qme")
            .unwrap()
            .iter()
            .any(|d| d.code == "E-Arity-Mismatch")
    );
}

struct CrossModBenchReport {
    label: String,
    num_modules: usize,
    total_loc: usize,
    total_fns: usize,
    cold_ms: f64,
    leaf_body_ms: f64,
    leaf_body_defs: u64,
    leaf_body_downstream: usize,
    mid_body_ms: f64,
    mid_body_defs: u64,
    mid_body_downstream: usize,
    mid_sig_break_ms: f64,
    mid_sig_break_defs: u64,
    mid_sig_break_mods: usize,
    warm_noop_ms: f64,
    warm_noop_defs: u64,
}

fn run_cross_module_scale(
    label: &str,
    num_modules: usize,
    fns_per_module: usize,
    width: usize,
    trials: usize,
) -> CrossModBenchReport {
    let modules: Vec<String> = (0..num_modules)
        .map(|i| format!("pkg_{i:0width$}.qme"))
        .collect();
    let mut sources = Vec::with_capacity(num_modules);
    let mut total_loc = 0usize;
    for i in 0..num_modules {
        let src = generate_chained_module(i, fns_per_module, width, None, false);
        total_loc += src.lines().count();
        sources.push(src);
    }
    let total_fns = num_modules * fns_per_module;
    let leaf_idx = num_modules - 1;
    let mid_idx = num_modules / 2;
    let mid_downstream_idx = mid_idx + 1;

    // 1. Cold full check across all chained modules
    let t_cold = Instant::now();
    let mut db = QmeSalsaDb::new();
    for (m, src) in modules.iter().zip(sources.iter()) {
        db.set_module_source(m, src.clone());
    }
    let cold_summary = black_box(db.check_workspace_incremental());
    let cold_ms = t_cold.elapsed().as_secs_f64() * 1000.0;
    assert!(
        cold_summary.is_ok(),
        "cold check failed: {:?}",
        cold_summary.diagnostics_by_module
    );
    assert_eq!(cold_summary.total_modules, num_modules);
    assert_eq!(cold_summary.total_definitions, total_fns);
    assert_eq!(cold_summary.defs_recomputed, total_fns as u64);

    // 2. `body_edit_leaf_check`: edit 1 function body in leaf module -> 1 def recomputed, 0 downstream!
    let mut leaf_times = Vec::with_capacity(trials);
    let mut leaf_body_defs = 0u64;
    let mut leaf_body_downstream = 0usize;
    let leaf_iface_before = db
        .module_interface_hash(&modules[leaf_idx])
        .expect("leaf interface hash");
    for t in 0..trials {
        let edited = generate_chained_module(
            leaf_idx,
            fns_per_module,
            width,
            Some((0, 700 + t as i64)),
            false,
        );
        let start = Instant::now();
        db.set_module_source(&modules[leaf_idx], edited);
        let summary = black_box(db.check_workspace_incremental());
        leaf_times.push(start.elapsed().as_secs_f64() * 1000.0);

        assert!(summary.is_ok());
        assert_eq!(
            db.module_interface_hash(&modules[leaf_idx]).as_ref(),
            Some(&leaf_iface_before)
        );
        assert_eq!(summary.defs_recomputed, 1);
        assert_eq!(summary.modules_rechecked, 1);
        assert_eq!(summary.rechecked_modules, vec![modules[leaf_idx].clone()]);
        leaf_body_defs = summary.defs_recomputed;
        leaf_body_downstream = summary.modules_rechecked - 1;
    }

    // 3. `body_edit_mid_check`: edit 1 exported function body (`f0000`, called by `mid + 1`!)
    //    -> ModuleInterface hash UNCHANGED -> 1 def recomputed, 0 downstream modules!
    let mut mid_body_times = Vec::with_capacity(trials);
    let mut mid_body_defs = 0u64;
    let mut mid_body_downstream = 0usize;
    let mid_iface_before = db
        .module_interface_hash(&modules[mid_idx])
        .expect("mid interface hash");
    for t in 0..trials {
        let edited = generate_chained_module(
            mid_idx,
            fns_per_module,
            width,
            Some((0, 900 + t as i64)),
            false,
        );
        let start = Instant::now();
        db.set_module_source(&modules[mid_idx], edited);
        let summary = black_box(db.check_workspace_incremental());
        mid_body_times.push(start.elapsed().as_secs_f64() * 1000.0);

        assert!(summary.is_ok());
        assert_eq!(
            db.module_interface_hash(&modules[mid_idx]).as_ref(),
            Some(&mid_iface_before),
            "mid body edit must preserve ModuleInterface hash"
        );
        assert_eq!(
            summary.defs_recomputed, 1,
            "mid body edit must recompute ONLY 1 def"
        );
        assert_eq!(
            summary.modules_rechecked, 1,
            "mid body edit must cause 0 downstream module invalidations"
        );
        assert_eq!(summary.rechecked_modules, vec![modules[mid_idx].clone()]);
        mid_body_defs = summary.defs_recomputed;
        mid_body_downstream = summary.modules_rechecked - 1;
    }

    // 4. `sig_edit_mid_break_check`: change arity of exported `f0000` in mid-chain module
    //    -> direct importer (`mid + 1`) catches `E-Arity-Mismatch` immediately!
    //    -> propagation STOPS at `mid + 1` (0 cascade to `mid + 2 .. leaf`)!
    let mut sig_break_times = Vec::with_capacity(trials);
    let mut mid_sig_break_defs = 0u64;
    let mut mid_sig_break_mods = 0usize;
    for t in 0..trials {
        // Restore clean mid module before each break trial so every trial measures the full break transition.
        let clean_mid = generate_chained_module(
            mid_idx,
            fns_per_module,
            width,
            Some((0, 1200 + t as i64)),
            false,
        );
        db.set_module_source(&modules[mid_idx], clean_mid);
        let restored = db.check_workspace_incremental();
        assert!(restored.is_ok());

        let broken_mid = generate_chained_module(
            mid_idx,
            fns_per_module,
            width,
            Some((0, 1200 + t as i64)),
            true,
        );
        let start = Instant::now();
        db.set_module_source(&modules[mid_idx], broken_mid);
        let summary = black_box(db.check_workspace_incremental());
        sig_break_times.push(start.elapsed().as_secs_f64() * 1000.0);

        assert!(!summary.is_ok(), "signature break MUST be caught!");
        assert_eq!(summary.modules_with_errors, 1);
        let diags = summary
            .diagnostics_by_module
            .get(&modules[mid_downstream_idx])
            .expect("direct downstream importer must report diagnostic");
        assert!(
            diags.iter().any(|d| d.code == "E-Arity-Mismatch"),
            "expected E-Arity-Mismatch in {}, got: {diags:?}",
            modules[mid_downstream_idx]
        );
        assert_eq!(
            summary.rechecked_modules,
            vec![
                modules[mid_idx].clone(),
                modules[mid_downstream_idx].clone()
            ],
            "signature break must invalidate ONLY edited module + direct importer"
        );
        assert_eq!(
            summary.defs_recomputed, 2,
            "only edited fn + direct downstream caller should recompute"
        );
        mid_sig_break_defs = summary.defs_recomputed;
        mid_sig_break_mods = summary.modules_rechecked;
    }

    // Restore clean state before measuring `warm_noop_check`.
    db.set_module_source(
        &modules[mid_idx],
        generate_chained_module(mid_idx, fns_per_module, width, None, false),
    );
    let clean_again = db.check_workspace_incremental();
    assert!(clean_again.is_ok());

    // 5. `warm_noop_check`: full workspace check with zero edits -> 0 defs recomputed!
    let mut noop_times = Vec::with_capacity(trials);
    let mut warm_noop_defs = 0u64;
    for _ in 0..trials {
        let start = Instant::now();
        let summary = black_box(db.check_workspace_incremental());
        noop_times.push(start.elapsed().as_secs_f64() * 1000.0);
        assert!(summary.is_ok());
        assert_eq!(summary.defs_recomputed, 0);
        assert_eq!(summary.modules_rechecked, 0);
        warm_noop_defs = summary.defs_recomputed;
    }

    CrossModBenchReport {
        label: label.to_string(),
        num_modules,
        total_loc,
        total_fns,
        cold_ms,
        leaf_body_ms: median_ms(leaf_times),
        leaf_body_defs,
        leaf_body_downstream,
        mid_body_ms: median_ms(mid_body_times),
        mid_body_defs,
        mid_body_downstream,
        mid_sig_break_ms: median_ms(sig_break_times),
        mid_sig_break_defs,
        mid_sig_break_mods,
        warm_noop_ms: median_ms(noop_times),
        warm_noop_defs,
    }
}

#[test]
fn cross_module_compile_scale_benchmark_vs_blood() {
    #[cfg(debug_assertions)]
    let (bench_a, bench_b) = (
        run_cross_module_scale("Bench A DEBUG (20-mod chain)", 20, 5, 3, 2),
        run_cross_module_scale("Bench B DEBUG (10-pkg chain)", 10, 5, 2, 2),
    );

    #[cfg(not(debug_assertions))]
    let (bench_a, bench_b) = (
        run_cross_module_scale("Bench A: 500-Mod 1M LOC", 500, 200, 3, 5),
        run_cross_module_scale("Bench B: 50-Pkg 100k LOC", 50, 200, 2, 5),
    );

    println!();
    println!("========================================================================================================================");
    println!("Core-QME `qme-salsa` (salsa 0.29.0) Cross-Module 2-Tier Early-Cutoff `compile-scale` Benchmark");
    println!("========================================================================================================================");
    println!(
        "| {:<24} | {:>5} | {:>9} | {:>11} | {:>10} | {:>10} | {:>13} | {:>9} | {:>8} |",
        "Workspace",
        "Mods",
        "LOC",
        "Cold (ms)",
        "Leaf Body",
        "Mid Body",
        "Mid Sig Break",
        "Warm Noop",
        "Cascade"
    );
    println!(
        "|{:-<26}|{:-<7}|{:-<11}|{:-<13}|{:-<12}|{:-<12}|{:-<15}|{:-<11}|{:-<10}|",
        "", "", "", "", "", "", "", "", ""
    );

    for r in [&bench_a, &bench_b] {
        println!(
            "| {:<24} | {:>5} | {:>9} | {:>8.2} ms | {:>7.2} ms | {:>7.2} ms | {:>10.2} ms | {:>6.3} ms | {:>3} / {:<2} |",
            r.label,
            r.num_modules,
            r.total_loc,
            r.cold_ms,
            r.leaf_body_ms,
            r.mid_body_ms,
            r.mid_sig_break_ms,
            r.warm_noop_ms,
            r.mid_body_downstream,
            r.mid_sig_break_mods
        );
        assert_eq!(r.leaf_body_defs, 1);
        assert_eq!(r.leaf_body_downstream, 0);
        assert_eq!(r.mid_body_defs, 1);
        assert_eq!(r.mid_body_downstream, 0);
        assert_eq!(r.mid_sig_break_defs, 2);
        assert_eq!(r.mid_sig_break_mods, 2);
        assert_eq!(r.warm_noop_defs, 0);
    }

    println!("------------------------------------------------------------------------------------------------------------------------");
    println!("Cascade column: `<mid-body downstream modules> / <mid-sig-break total rechecked modules>`");
    println!(
        "  Bench A ({} mods, {} LOC, {} fns): body edit = {} def / 0 downstream; sig break = {} defs / {} mods caught!",
        bench_a.num_modules,
        bench_a.total_loc,
        bench_a.total_fns,
        bench_a.mid_body_defs,
        bench_a.mid_sig_break_defs,
        bench_a.mid_sig_break_mods
    );
    println!(
        "  Bench B ({} mods, {} LOC, {} fns): body edit = {} def / 0 downstream; sig break = {} defs / {} mods caught!",
        bench_b.num_modules,
        bench_b.total_loc,
        bench_b.total_fns,
        bench_b.mid_body_defs,
        bench_b.mid_sig_break_defs,
        bench_b.mid_sig_break_mods
    );
    println!("------------------------------------------------------------------------------------------------------------------------");
    println!("Published `anomalyco/blood-benchmarks/benches/compile-scale` (1.045M LOC, CLI process spawn):");
    println!("  Blood v0.0.17: leaf_edit = 77.84 ms | mid_edit = 80.53 ms | warm_noop_test = 46.71 ms");
    println!("  Cargo check  : leaf_edit = 541.2 ms | mid_edit = 7568 ms  | warm_noop_test = 14182 ms");
    println!("Note: Core-QME measures persistent in-memory `QmeSalsaDb` with real cross-module `// use`");
    println!("  import chains, SHA-256 `ModuleInterface` signature tables, and 2-tier Salsa early cutoff.");
    println!("========================================================================================================================");

    #[cfg(not(debug_assertions))]
    {
        assert_eq!(bench_a.total_loc, 1_000_000);
        assert_eq!(bench_a.total_fns, 100_000);
        assert_eq!(bench_b.total_loc, 100_000);
        assert_eq!(bench_b.total_fns, 10_000);
        assert!(
            bench_b.mid_body_ms < 250.0 && bench_b.leaf_body_ms < 250.0,
            "Gate 3 100k LOC incremental check exceeded 250ms budget: leaf={:.2}ms mid={:.2}ms",
            bench_b.leaf_body_ms,
            bench_b.mid_body_ms
        );
    }
}
