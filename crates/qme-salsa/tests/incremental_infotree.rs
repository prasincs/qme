//! M2 Integration & Latency Tests for `qme-salsa` (`salsa 0.29` Incremental Engine + `InfoTree`).
//!
//! Validates on real large `.qme` programs (`fe25519_mul.qme`, `aes256_consttime.qme`,
//! `roaring_bitmap.qme`) plus effect/zoom/cycle test modules:
//! 1. **0 spurious recomputations** on comment/whitespace edits and unrelated definition edits.
//! 2. Exact downstream dependent invalidation when a called function, effect, or zoom edge changes.
//! 3. Incremental single-definition re-check latency well under Gate 3's `< 250ms` target.
//! 4. SHA-256 collision-resistance (distinct definition names with identical bodies never alias).
//! 5. Deterministic `InfoTree` JSON serialization across repeated runs.

use qme_core::cbpv::Universe;
use qme_core::lang::{AutoBadge, check_source};
use qme_core::zoom::LivenessBadge;
use qme_salsa::{DefKind, ModuleInfoTree, ObsProbeKind, QmeSalsaDb};
use std::path::PathBuf;
use std::time::Instant;

fn load_example(filename: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
        .join(filename);
    std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed to read example {}: {e}", path.display()))
}

#[test]
fn fe25519_mul_zero_spurious_recomputations_and_downstream_propagation() {
    let module = "examples/fe25519_mul.qme";
    let src = load_example("fe25519_mul.qme");

    let baseline_report = check_source(&src);
    assert!(
        baseline_report.is_ok(),
        "fe25519_mul.qme baseline check failed: {:?}",
        baseline_report.diagnostics
    );

    let mut db = QmeSalsaDb::new();
    db.set_module_source(module, src.clone());

    let report_1 = db.check_module(module).expect("module check report");
    assert!(
        report_1.is_ok(),
        "incremental check failed: {:?}",
        report_1.diagnostics
    );
    assert_eq!(report_1.functions.len(), baseline_report.functions.len());
    assert_eq!(
        report_1.verified_edges.len(),
        baseline_report.verified_edges.len()
    );
    assert_eq!(
        report_1.debug_zooms.len(),
        baseline_report.debug_zooms.len()
    );

    let tree_1 = db.module_info_tree(module).expect("module info tree");
    assert!(tree_1.parse_error.is_none());
    assert!(tree_1.definition_order.len() >= 13);

    // Inspect rich DefInfoTree metadata on `fe25519_mul`
    let mul_info = tree_1.definitions.get("fe25519_mul").expect("fe25519_mul");
    assert_eq!(mul_info.def_kind, DefKind::Fn);
    assert!(mul_info.span.line > 100);
    assert_eq!(mul_info.content_hash.as_hex().len(), 64);
    assert!(mul_info.binding_modes.iter().any(|b| b.is_unique));
    assert!(mul_info.binding_modes.iter().any(|b| b.is_local));
    let mul_dz = mul_info.debug_zoom.as_ref().expect("debug zoom");
    assert_eq!(mul_dz.universe, Universe::Obs0);
    assert_eq!(mul_dz.badge, AutoBadge::AutoTs);
    assert!(mul_dz.l0.statement_count > 0);
    assert!(!mul_dz.l1.unique_resources.is_empty());
    assert_eq!(mul_info.obs_probes.len(), 1);
    assert_eq!(mul_info.obs_probes[0].universe, Universe::Obs0);
    assert_eq!(mul_info.obs_probes[0].kind, ObsProbeKind::Probe);
    assert!(mul_info.obs_probes[0].erased_before_mir);

    // Inspect verified zoom edge metadata
    let zoom_info = tree_1
        .definitions
        .get("Fe25519RadixPolymorphic")
        .expect("Fe25519RadixPolymorphic");
    assert_eq!(zoom_info.def_kind, DefKind::Zoom);
    assert_eq!(zoom_info.verified_zoom_badge, Some(LivenessBadge::Ts));

    let all_defs = db.definition_names(module);
    for def in &all_defs {
        assert_eq!(db.check_recompute_count(module, def), 1, "initial check {def}");
        assert_eq!(
            db.infotree_recompute_count(module, def),
            1,
            "initial infotree {def}"
        );
    }

    // 1. Comment-only + whitespace + line-shift edit at TOP of file AND inside `fe25519_mul`
    let commented_src = format!(
        "// Prepended comment line 1\n// Prepended comment line 2\n\n{}",
        src.replace(
            "let limb_count: Int = region r {",
            "// inline comment inside fe25519_mul\n  let limb_count: Int = region r {"
        )
    );
    db.set_module_source(module, commented_src.clone());
    let report_comment = db.check_module(module).expect("comment check");
    assert!(report_comment.is_ok());
    let tree_comment = db.module_info_tree(module).expect("comment tree");

    // Live span shifted down by 3 lines, yet ZERO definitions recomputed!
    let shifted_mul = tree_comment
        .definitions
        .get("fe25519_mul")
        .expect("shifted fe25519_mul");
    assert_eq!(shifted_mul.span.line, mul_info.span.line + 3);
    assert_eq!(shifted_mul.content_hash, mul_info.content_hash);

    for def in &all_defs {
        assert_eq!(
            db.check_recompute_count(module, def),
            1,
            "comment-only edit MUST cause 0 check recomputations for `{def}`"
        );
        assert_eq!(
            db.infotree_recompute_count(module, def),
            1,
            "comment-only edit MUST cause 0 infotree recomputations for `{def}`"
        );
    }

    // 2. Edit leaf function `demo_multiarch_fe25519` ONLY
    let edited_leaf = commented_src.replace(
        "return (ok51, ok2625, ok42);",
        "let all_ok: Bool = ok51 && ok2625 && ok42;\n  obs { #probe(all_ok); }\n  return (ok51, ok2625, ok42);",
    );
    assert_ne!(edited_leaf, commented_src);

    let t0 = Instant::now();
    db.set_module_source(module, edited_leaf.clone());
    let report_leaf = db.check_module(module).expect("leaf edit check");
    let tree_leaf = db.module_info_tree(module).expect("leaf edit tree");
    let leaf_elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    println!("[qme-salsa latency] fe25519_mul.qme single-def leaf edit: {leaf_elapsed_ms:.3} ms");

    assert!(report_leaf.is_ok());
    assert!(
        leaf_elapsed_ms < 250.0,
        "incremental re-check latency {leaf_elapsed_ms:.3}ms exceeded 250ms Gate 3 budget"
    );
    assert_eq!(
        tree_leaf
            .definitions
            .get("demo_multiarch_fe25519")
            .unwrap()
            .obs_probes
            .len(),
        1
    );

    for def in &all_defs {
        let expected = if def == "demo_multiarch_fe25519" { 2 } else { 1 };
        assert_eq!(
            db.check_recompute_count(module, def),
            expected,
            "leaf edit check count mismatch for `{def}`"
        );
        assert_eq!(
            db.infotree_recompute_count(module, def),
            expected,
            "leaf edit infotree count mismatch for `{def}`"
        );
    }

    // 3. Edit `radix_x86_64_u64` -> ONLY `radix_x86_64_u64` and its caller `demo_multiarch_fe25519` recompute!
    let edited_dep = edited_leaf.replace(
        "return Array::fill(5, 51);",
        "let limbs: unique Array<Int, 5> = Array::fill(5, 51);\n  return limbs;",
    );
    assert_ne!(edited_dep, edited_leaf);

    db.set_module_source(module, edited_dep);
    let report_dep = db.check_module(module).expect("dep edit check");
    let _tree_dep = db.module_info_tree(module).expect("dep edit tree");
    assert!(report_dep.is_ok());

    for def in &all_defs {
        let expected_check = match def.as_str() {
            "demo_multiarch_fe25519" => 3,
            "radix_x86_64_u64" => 2,
            _ => 1,
        };
        // Second-stage Salsa early cutoff: `check_definition(demo_multiarch_fe25519)` re-ran
        // because its dependency `radix_x86_64_u64` changed, produced an equal `DefCheckSummary`,
        // and Salsa skipped rebuilding `build_definition_info_tree(demo_multiarch_fe25519)`!
        let expected_infotree = match def.as_str() {
            "demo_multiarch_fe25519" => 2,
            "radix_x86_64_u64" => 2,
            _ => 1,
        };
        assert_eq!(
            db.check_recompute_count(module, def),
            expected_check,
            "downstream propagation check count mismatch for `{def}`"
        );
        assert_eq!(
            db.infotree_recompute_count(module, def),
            expected_infotree,
            "downstream early-cutoff infotree count mismatch for `{def}`"
        );
    }
}

#[test]
fn aes256_consttime_incremental_infotree_and_latency() {
    let module = "examples/aes256_consttime.qme";
    let src = load_example("aes256_consttime.qme");
    let baseline = check_source(&src);
    assert!(baseline.is_ok());

    let mut db = QmeSalsaDb::new();
    db.set_module_source(module, src.clone());
    let r1 = db.check_module(module).expect("aes check");
    assert!(r1.is_ok());
    assert_eq!(r1.functions.len(), baseline.functions.len());
    let tree_1 = db.module_info_tree(module).expect("aes tree");

    let bs_info = tree_1
        .definitions
        .get("aes256_encrypt_bitsliced_ct")
        .expect("aes256_encrypt_bitsliced_ct");
    assert_eq!(bs_info.obs_probes.len(), 1);
    assert_eq!(bs_info.obs_probes[0].universe, Universe::Obs0);
    assert_eq!(
        tree_1
            .definitions
            .get("Aes256BitslicedZoom")
            .unwrap()
            .verified_zoom_badge,
        Some(LivenessBadge::Ts)
    );

    let all_defs = db.definition_names(module);

    // Comment-only edit -> 0 recomputations
    let comment_src = format!("// AES-256 comment edit\n{src}");
    db.set_module_source(module, comment_src.clone());
    let _ = db.check_module(module);
    let _ = db.module_info_tree(module);
    for def in &all_defs {
        assert_eq!(db.check_recompute_count(module, def), 1);
        assert_eq!(db.infotree_recompute_count(module, def), 1);
    }

    // Leaf edit (`demo_aes256_nist_fips197`) -> ONLY 1 def recomputes
    let leaf_src = comment_src.replace(
        "return (nist_ok, eq_spec);",
        "let both: Bool = nist_ok && eq_spec;\n  obs { #probe(both); }\n  return (nist_ok, eq_spec);",
    );
    let t0 = Instant::now();
    db.set_module_source(module, leaf_src.clone());
    let r2 = db.check_module(module).expect("aes leaf check");
    let _t2 = db.module_info_tree(module).expect("aes leaf tree");
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    println!("[qme-salsa latency] aes256_consttime.qme single-def leaf edit: {elapsed_ms:.3} ms");

    assert!(r2.is_ok());
    assert!(
        elapsed_ms < 250.0,
        "aes256 incremental latency {elapsed_ms:.3}ms exceeded 250ms budget"
    );

    for def in &all_defs {
        let expected = if def == "demo_aes256_nist_fips197" {
            2
        } else {
            1
        };
        assert_eq!(db.check_recompute_count(module, def), expected, "{def}");
        assert_eq!(db.infotree_recompute_count(module, def), expected, "{def}");
    }

    // Mid-graph edit (`rotl8`): bitsliced-only helpers MUST NOT recompute!
    let rotl_src = leaf_src.replace(
        "return ((x << n) | (x >> (8 - n))) & 0xFF;",
        "let rotated: Int = ((x << n) | (x >> (8 - n))) & 0xFF;\n  return rotated;",
    );
    db.set_module_source(module, rotl_src);
    let r3 = db.check_module(module).expect("aes rotl8 check");
    let _t3 = db.module_info_tree(module).expect("aes rotl8 tree");
    assert!(r3.is_ok());

    for unaffected in [
        "Aes256Fips197Spec",
        "gf256_mul_ct",
        "gf256_inv_ct",
        "bitslice_pack",
        "bitslice_unpack",
        "gf256_sq_bs",
        "gf256_mul_bs",
        "sub_bytes_bs",
        "repeat_mask16",
        "shift_rows_plane",
        "shift_rows_bs",
        "mix_columns_bs",
        "xor_planes",
    ] {
        assert_eq!(
            db.check_recompute_count(module, unaffected),
            1,
            "bitsliced/unrelated fn `{unaffected}` must not recompute on `rotl8` edit"
        );
    }
    assert_eq!(db.check_recompute_count(module, "rotl8"), 2);
    assert_eq!(db.check_recompute_count(module, "sbox_algebraic_ct"), 2);
    assert_eq!(db.check_recompute_count(module, "aes256_expand_key"), 2);
}

#[test]
fn roaring_bitmap_incremental_infotree_and_latency() {
    let module = "examples/roaring_bitmap.qme";
    let src = load_example("roaring_bitmap.qme");
    let baseline = check_source(&src);
    assert!(baseline.is_ok());

    let mut db = QmeSalsaDb::new();
    db.set_module_source(module, src.clone());
    let r1 = db.check_module(module).expect("roaring check");
    assert!(r1.is_ok(), "{:?}", r1.diagnostics);
    assert_eq!(r1.functions.len(), baseline.functions.len());
    assert_eq!(r1.verified_edges.len(), baseline.verified_edges.len());

    let tree_1 = db.module_info_tree(module).expect("roaring tree");
    assert_eq!(tree_1.total_obs_probes(), 2);
    assert_eq!(
        tree_1
            .definitions
            .get("RoaringAndZoom")
            .unwrap()
            .verified_zoom_badge,
        Some(LivenessBadge::Ts)
    );

    let all_defs = db.definition_names(module);
    assert!(all_defs.len() >= 20);

    // Comment-only edit -> 0 recomputations
    let comment_src = format!("{src}\n// trailing comment\n");
    db.set_module_source(module, comment_src.clone());
    let _ = db.check_module(module);
    let _ = db.module_info_tree(module);
    for def in &all_defs {
        assert_eq!(db.check_recompute_count(module, def), 1);
        assert_eq!(db.infotree_recompute_count(module, def), 1);
    }

    // Single-def leaf edit (`demo_roaring_containers`) -> ONLY 1 def recomputes
    let leaf_src = comment_src.replace(
        "return (inter_ok, opt_chose_run, uni_ok);",
        "let summary_ok: Bool = inter_ok && opt_chose_run && uni_ok;\n  obs { #probe(summary_ok); }\n  return (inter_ok, opt_chose_run, uni_ok);",
    );
    let t0 = Instant::now();
    db.set_module_source(module, leaf_src);
    let r2 = db.check_module(module).expect("roaring leaf check");
    let _t2 = db.module_info_tree(module).expect("roaring leaf tree");
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    println!("[qme-salsa latency] roaring_bitmap.qme single-def leaf edit: {elapsed_ms:.3} ms");

    assert!(r2.is_ok());
    assert!(
        elapsed_ms < 250.0,
        "roaring_bitmap incremental latency {elapsed_ms:.3}ms exceeded 250ms budget"
    );

    for def in &all_defs {
        let expected = if def == "demo_roaring_containers" {
            2
        } else {
            1
        };
        assert_eq!(db.check_recompute_count(module, def), expected, "{def}");
        assert_eq!(db.infotree_recompute_count(module, def), expected, "{def}");
    }
}

#[test]
fn sha256_collision_resistance_distinct_names_identical_bodies() {
    let mut db = QmeSalsaDb::new();
    let src_m1 = r#"
        fn alpha(x: Int) -> Int {
            return x + 1;
        }
        fn beta(x: Int) -> Int {
            return x + 1;
        }
    "#;
    let src_m2 = r#"
        fn alpha(x: Int) -> Int {
            return x + 1;
        }
    "#;

    db.set_module_source("mod_a.qme", src_m1);
    db.set_module_source("mod_b.qme", src_m2);

    let h_a_alpha = db.definition_hash("mod_a.qme", "alpha").unwrap();
    let h_a_beta = db.definition_hash("mod_a.qme", "beta").unwrap();
    let h_b_alpha = db.definition_hash("mod_b.qme", "alpha").unwrap();

    assert_eq!(h_a_alpha.as_hex().len(), 64);
    assert_eq!(h_a_beta.as_hex().len(), 64);
    assert_eq!(h_b_alpha.as_hex().len(), 64);
    assert_ne!(
        h_a_alpha, h_a_beta,
        "distinct def names with identical bodies MUST have distinct SHA-256 hashes"
    );
    assert_ne!(
        h_a_alpha, h_b_alpha,
        "distinct module paths with identical defs MUST have distinct SHA-256 hashes"
    );

    let t_a_alpha = db.definition_info_tree("mod_a.qme", "alpha").unwrap();
    let t_a_beta = db.definition_info_tree("mod_a.qme", "beta").unwrap();
    let t_b_alpha = db.definition_info_tree("mod_b.qme", "alpha").unwrap();
    assert_eq!(t_a_alpha.def_name, "alpha");
    assert_eq!(t_a_beta.def_name, "beta");
    assert_eq!(t_b_alpha.module_path, "mod_b.qme");

    // Editing `mod_a.qme::alpha` leaves `mod_a.qme::beta` and `mod_b.qme::alpha` untouched
    let src_m1_edited = r#"
        fn alpha(x: Int) -> Int {
            return x + 2;
        }
        fn beta(x: Int) -> Int {
            return x + 1;
        }
    "#;
    db.set_module_source("mod_a.qme", src_m1_edited);
    let _ = db.module_info_tree("mod_a.qme");
    let _ = db.module_info_tree("mod_b.qme");

    assert_eq!(db.infotree_recompute_count("mod_a.qme", "alpha"), 2);
    assert_eq!(db.infotree_recompute_count("mod_a.qme", "beta"), 1);
    assert_eq!(db.infotree_recompute_count("mod_b.qme", "alpha"), 1);
}

#[test]
fn deterministic_infotree_json_across_repeated_runs() {
    for filename in [
        "fe25519_mul.qme",
        "aes256_consttime.qme",
        "roaring_bitmap.qme",
    ] {
        let src = load_example(filename);
        let mut db1 = QmeSalsaDb::new();
        let mut db2 = QmeSalsaDb::new();

        db1.set_module_source(filename, src.clone());
        db2.set_module_source(filename, src);

        let tree1 = db1.module_info_tree(filename).expect("tree1");
        let tree2 = db2.module_info_tree(filename).expect("tree2");

        let json1 = tree1.to_deterministic_json().expect("json1");
        let json2 = tree2.to_deterministic_json().expect("json2");
        assert_eq!(
            json1, json2,
            "InfoTree JSON for {filename} MUST be byte-for-byte deterministic"
        );

        let decoded: ModuleInfoTree =
            serde_json::from_str(&json1).expect("ModuleInfoTree JSON roundtrip");
        assert_eq!(decoded, tree1);
    }
}

#[test]
fn effects_zoom_chains_modes_and_mutual_recursion_cycle_safety() {
    let module = "synthetic_channel_and_cycles.qme";
    let src_v1 = r#"
        effect Yield : LinearOneShot {
            op yield_step() -> ()
        }

        extern fn close_tx(tx: 1 once Sender) -> ();

        spec L0 { invariant a == a; }
        spec L1 { invariant b == b; }
        spec L2 { invariant c == c; }

        fn send_once(tx: 1 once Sender, y: Cap<Yield>) -> () ! Yield {
            let _ = perform y.yield_step();
            obs { #diagram[channel](tx); }
            close_tx(tx);
            return ();
        }

        fn even(n: Nat) -> Bool {
            if n == 0 { return true; }
            return odd(n - 1);
        }

        fn odd(n: Nat) -> Bool {
            if n == 0 { return false; }
            return even(n - 1);
        }

        fn pure_const() -> Int {
            return 7;
        }

        zoom E01 : L0 <=[TS] L1 {
            sequential_bounded: true;
            invariant a == b;
            witness w := a;
        }

        zoom E12 : L1 <=[LIVE] L2 {
            invariant b == c;
            witness w := b;
        }

        zoom_chain ChannelChain <=[LIVE] {
            edges: [E01, E12];
            allow_ts_lift: true;
        }
    "#;

    let mut db = QmeSalsaDb::new();
    db.set_module_source(module, src_v1);

    let report_1 = db.check_module(module).expect("v1 check");
    assert!(
        report_1.is_ok(),
        "unexpected v1 diagnostics: {:?}",
        report_1.diagnostics
    );

    let tree_1 = db.module_info_tree(module).expect("v1 tree");
    let send_tree = tree_1.definitions.get("send_once").unwrap();
    assert!(send_tree.binding_modes.iter().any(|b| b.is_once));
    assert_eq!(send_tree.effect_row, vec!["Yield".to_string()]);
    assert_eq!(send_tree.obs_probes.len(), 1);
    assert_eq!(send_tree.obs_probes[0].kind, ObsProbeKind::Diagram);
    assert_eq!(send_tree.obs_probes[0].label.as_deref(), Some("channel"));
    assert_eq!(send_tree.obs_probes[0].universe, Universe::Obs0);

    let chain_tree = tree_1.definitions.get("ChannelChain").unwrap();
    assert_eq!(chain_tree.def_kind, DefKind::ZoomChain);
    assert_eq!(chain_tree.verified_zoom_badge, Some(LivenessBadge::Live));

    // Mutually recursive `even` <-> `odd` edit converges cleanly without panicking;
    // `pure_const`, `send_once`, and `ChannelChain` incur 0 recomputations!
    let src_v2 = src_v1.replace("if n == 0 { return true; }", "if n == 0 { return !false; }");
    db.set_module_source(module, src_v2.clone());
    let report_2 = db.check_module(module).expect("v2 check");
    assert!(report_2.is_ok());
    let _tree_2 = db.module_info_tree(module).expect("v2 tree");

    assert_eq!(db.check_recompute_count(module, "even"), 2);
    assert_eq!(db.check_recompute_count(module, "odd"), 2);
    assert_eq!(db.check_recompute_count(module, "pure_const"), 1);
    assert_eq!(db.check_recompute_count(module, "send_once"), 1);
    assert_eq!(db.check_recompute_count(module, "ChannelChain"), 1);

    // Changing `effect Yield : LinearOneShot` -> `Multishot` MUST invalidate `send_once`
    // and trigger `E-CFL-Violation` while leaving `pure_const`, `even`, `odd`, `ChannelChain` untouched!
    let src_v3 = src_v2.replace("effect Yield : LinearOneShot", "effect Yield : Multishot");
    db.set_module_source(module, src_v3);
    let report_3 = db.check_module(module).expect("v3 check");
    assert!(
        report_3
            .diagnostics
            .iter()
            .any(|d| d.code == "E-CFL-Violation"),
        "expected E-CFL-Violation when Yield becomes Multishot with live `once` tx, got: {:?}",
        report_3.diagnostics
    );

    assert_eq!(db.check_recompute_count(module, "Yield"), 2);
    assert_eq!(db.check_recompute_count(module, "send_once"), 2);
    assert_eq!(db.check_recompute_count(module, "pure_const"), 1);
    assert_eq!(db.check_recompute_count(module, "ChannelChain"), 1);

    // Verify genuine Salsa memo validation events fired
    let stats = db.stats();
    assert!(
        stats.salsa_validated_memo_events > 0,
        "expected real Salsa DidValidateMemoizedValue events, got {stats:?}"
    );
}

/// `square` is never called, only passed along, yet `apply` must see it and be rechecked with it.
#[test]
fn function_used_as_a_value_is_a_dependency() {
    let module = "fn_value.qme";
    let src = "fn square(x: Int) -> Int { return x * x; }
               fn apply(n: Int) -> Int { return range(0, n) |> map(square) |> sum; }";
    let mut db = QmeSalsaDb::new();
    db.set_module_source(module, src.to_string());
    let report = db.check_module(module).expect("check");
    assert!(report.is_ok(), "{:?}", report.diagnostics);

    db.set_module_source(module, src.replace("x * x", "x + x"));
    db.check_module(module).expect("recheck");
    assert_eq!(db.check_recompute_count(module, "apply"), 2);
}
