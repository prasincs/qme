#![forbid(unsafe_code)]
//! ADR-030: labels must not claim more than was checked.

use qme_core::lang::{AutoBadge, check_source};

fn badge(src: &str, name: &str) -> AutoBadge {
    let rep = check_source(src);
    assert!(rep.diagnostics.is_empty(), "{:?}", rep.diagnostics);
    rep.debug_zooms.iter().find(|z| z.fn_name == name).expect("fn").auto_badge
}

#[test]
fn recursion_without_a_measure_is_not_badged_terminating() {
    let self_rec = "fn spin(n: Int) -> Int { spin(n) }\n";
    assert_eq!(badge(self_rec, "spin"), AutoBadge::AutoTiUnproven);

    let mutual = "fn ping(n: Int) -> Int { pong(n) }\nfn pong(n: Int) -> Int { ping(n) }\nfn leaf(n: Int) -> Int { n }\nfn caller(n: Int) -> Int { ping(leaf(n)) }\n";
    assert_eq!(badge(mutual, "ping"), AutoBadge::AutoTiUnproven);
    assert_eq!(badge(mutual, "pong"), AutoBadge::AutoTiUnproven);
    // Calling into a cycle is not being on one; straight-line code stays `TS`.
    assert_eq!(badge(mutual, "caller"), AutoBadge::AutoTs);
    assert_eq!(badge(mutual, "leaf"), AutoBadge::AutoTs);
}

#[test]
fn recursion_with_a_decreases_measure_keeps_the_ts_badge() {
    let src = "fn down(n: Nat) -> Nat {\n  proof { decreases n; }\n  if n == 0 { 0 } else { down(n - 1) }\n}\n";
    assert_eq!(badge(src, "down"), AutoBadge::AutoTs);
}

#[test]
fn zoom_contract_status_never_says_verified() {
    assert_eq!(qme_core::zoom::ZOOM_CONTRACT_STATUS, "CONTRACT-CHECKED");
    assert!(qme_core::zoom::ZOOM_CONTRACT_CAVEAT.contains("not machine-linked"));
    assert!(AutoBadge::AutoTiUnproven.to_string().contains("recursion"));
}
