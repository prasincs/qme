#![forbid(unsafe_code)]
//! ADR-031: labels must not claim more than was checked.

use qme_core::lang::{AutoBadge, check_source};

fn badge(src: &str, name: &str) -> AutoBadge {
    let rep = check_source(src);
    assert!(rep.diagnostics.is_empty(), "{:?}", rep.diagnostics);
    rep.debug_zooms.iter().find(|z| z.fn_name == name).expect("fn").auto_badge
}

#[test]
fn recursion_is_not_badged_terminating() {
    let self_rec = "fn spin(n: Int) -> Int { spin(n) }\n";
    assert_eq!(badge(self_rec, "spin"), AutoBadge::AutoTiUnproven);

    let mutual = "fn ping(n: Int) -> Int { pong(n) }\nfn pong(n: Int) -> Int { ping(n) }\nfn leaf(n: Int) -> Int { n }\nfn caller(n: Int) -> Int { ping(leaf(n)) }\nfn outer(n: Int) -> Int { caller(n) }\nfn straight(n: Int) -> Int { leaf(n) }\n";
    assert_eq!(badge(mutual, "ping"), AutoBadge::AutoTiUnproven);
    assert_eq!(badge(mutual, "pong"), AutoBadge::AutoTiUnproven);
    // A caller of a `TI` callee cannot be promised to terminate, transitively.
    assert_eq!(badge(mutual, "caller"), AutoBadge::AutoTiUnproven);
    assert_eq!(badge(mutual, "outer"), AutoBadge::AutoTiUnproven);
    assert_eq!(badge(mutual, "leaf"), AutoBadge::AutoTs);
    assert_eq!(badge(mutual, "straight"), AutoBadge::AutoTs);
}

#[test]
fn callers_of_unbounded_loops_inherit_ti() {
    let src = "fn spin_loop(n: Int) -> Int {\n  let mut i: Int = n;\n  while i != 0 { i = i - 2; }\n  i\n}\nfn uses_loop(n: Int) -> Int { spin_loop(n) }\n";
    assert_eq!(badge(src, "spin_loop"), AutoBadge::AutoTiUnproven);
    assert_eq!(badge(src, "uses_loop"), AutoBadge::AutoTiUnproven);
}

/// `decreases` on a recursive function is not verified (descent is not SMT-checked), so it
/// must not earn `TS`: `spin` below carries a measure and still never terminates.
#[test]
fn an_unverified_decreases_clause_does_not_earn_ts_for_recursion() {
    let lying = "fn spin(n: Nat) -> Nat {\n  proof { decreases n; }\n  spin(n)\n}\n";
    assert_eq!(badge(lying, "spin"), AutoBadge::AutoTiUnproven);
    let honest = "fn down(n: Nat) -> Nat {\n  proof { decreases n; }\n  if n == 0 { 0 } else { down(n - 1) }\n}\n";
    assert_eq!(badge(honest, "down"), AutoBadge::AutoTiUnproven);
}

#[test]
fn zoom_contract_status_never_says_verified() {
    assert_eq!(qme_core::zoom::ZOOM_CONTRACT_STATUS, "CONTRACT-CHECKED");
    assert!(qme_core::zoom::ZOOM_CONTRACT_CAVEAT.contains("not machine-linked"));
    assert!(AutoBadge::AutoTiUnproven.to_string().contains("recursion"));
}
