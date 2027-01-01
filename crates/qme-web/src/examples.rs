//! Curated `.qme` showcase and adversarial example catalog embedded at compile time.

#![forbid(unsafe_code)]

use qme_core::codegen_rust::IntWidth;

/// Category for curated playground examples.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExampleKind {
    Showcase,
    Adversarial,
}

/// Static descriptor for a curated `.qme` program in the browser playground.
#[derive(Debug, Clone, Copy)]
pub struct CuratedExample {
    pub id: &'static str,
    pub label: &'static str,
    pub kind: ExampleKind,
    pub path: &'static str,
    pub summary: &'static str,
    pub default_entry: Option<&'static str>,
    pub default_int_arg: Option<i128>,
    pub int_width: IntWidth,
    pub expected_errors: &'static [&'static str],
    pub source: &'static str,
}

pub const CURATED_EXAMPLES: &[CuratedExample] = &[
    CuratedExample {
        id: "async_channel_l3",
        label: "4-Layer Bounded Channel (L0..L3, LIVE)",
        kind: ExampleKind::Showcase,
        path: "examples/async_channel_l3.qme",
        summary: "Flagship M3/M4 colorless-async bounded FIFO channel: Perceus L0 ring buffer refining through L1/L2 to a 13-LOC L3 spec (29.38x zoom, 44 SMT VCs, LIVE badge, 0 B Grade-0 erasure).",
        default_entry: Some("demo_async_channel_l3"),
        default_int_arg: None,
        int_width: IntWidth::I64,
        expected_errors: &[],
        source: include_str!("../../../examples/async_channel_l3.qme"),
    },
    CuratedExample {
        id: "sieve_of_eratosthenes",
        label: "Sieve of Eratosthenes (Perceus unique Array)",
        kind: ExampleKind::Showcase,
        path: "examples/sieve_of_eratosthenes.qme",
        summary: "In-place Perceus mutation over `unique Array<Bool, n>` with Grade-0 `obs { #probe(...); }` that erases to 0 bytes in native & Wasm binaries.",
        default_entry: Some("demo_sieve_20"),
        default_int_arg: None,
        int_width: IntWidth::I64,
        expected_errors: &[],
        source: include_str!("../../../examples/sieve_of_eratosthenes.qme"),
    },
    CuratedExample {
        id: "fe25519_mul",
        label: "Curve25519 Radix-Polymorphic Mul (comptime)",
        kind: ExampleKind::Showcase,
        path: "examples/fe25519_mul.qme",
        summary: "Single `comptime` radix-polymorphic GF(2^255-19) field arithmetic verified across 5x51, 10x25.5, and 6x42 limb layouts with a TS Semantic Zoom edge.",
        default_entry: Some("demo_multiarch_fe25519"),
        default_int_arg: None,
        int_width: IntWidth::I128,
        expected_errors: &[],
        source: include_str!("../../../examples/fe25519_mul.qme"),
    },
    CuratedExample {
        id: "aes256_consttime",
        label: "AES-256 Bitsliced Constant-Time (FIPS-197)",
        kind: ExampleKind::Showcase,
        path: "examples/aes256_consttime.qme",
        summary: "8-plane bitsliced constant-time AES-256 verified against NIST FIPS-197 Appendix C.3 and checked by Core-QME's `secret` timing-leak lattice.",
        default_entry: Some("demo_aes256_nist_fips197"),
        default_int_arg: None,
        int_width: IntWidth::I64,
        expected_errors: &[],
        source: include_str!("../../../examples/aes256_consttime.qme"),
    },
    CuratedExample {
        id: "effect_handler_bench",
        label: "Compiled Effect Handler (LinearOneShot, 1.29 ns)",
        kind: ExampleKind::Showcase,
        path: "examples/effect_handler_bench.qme",
        summary: "User-defined stateful `provide y : Cap<Yield> with { op step ... }` compiled with zero heap frames (1.29 ns/resume native, 0.998x vs Rust).",
        default_entry: Some("demo_effect_bench"),
        default_int_arg: None,
        int_width: IntWidth::I64,
        expected_errors: &[],
        source: include_str!("../../../examples/effect_handler_bench.qme"),
    },
    CuratedExample {
        id: "user_handlers_demo",
        label: "User Handlers: Linear, Abortive + defer, Multishot",
        kind: ExampleKind::Showcase,
        path: "examples/user_handlers_demo.qme",
        summary: "Demonstrates all 3 Control-Flow Linearity modes in one module: stateful LinearOneShot, AbortiveOneShot with LIFO `defer`, and branching Multishot.",
        default_entry: Some("demo_handler_a"),
        default_int_arg: Some(5),
        int_width: IntWidth::I64,
        expected_errors: &[],
        source: include_str!("../../../examples/user_handlers_demo.qme"),
    },
    CuratedExample {
        id: "blood_json_parser",
        label: "Blood-Class Streaming JSON Parser",
        kind: ExampleKind::Showcase,
        path: "examples/blood_json_parser.qme",
        summary: "Real streaming JSON parser with explicit `! IO` separation, register cursors, and unique stack buffers matching safe Rust within 0.95x-1.07x.",
        default_entry: Some("demo_blood_json"),
        default_int_arg: None,
        int_width: IntWidth::I64,
        expected_errors: &[],
        source: include_str!("../../../examples/blood_json_parser.qme"),
    },
    CuratedExample {
        id: "29_nat_negative_ex_falso",
        label: "[Must-Fail] 29: Negative Nat Ex-Falso Attack",
        kind: ExampleKind::Adversarial,
        path: "examples/adversarial/29_nat_negative_ex_falso.qme",
        summary: "Blocks smuggling `-1` into `Nat` so SMT cannot derive `0 == 1` ex falso.",
        default_entry: None,
        default_int_arg: None,
        int_width: IntWidth::I64,
        expected_errors: &["E-Type-Mismatch"],
        source: include_str!("../../../examples/adversarial/29_nat_negative_ex_falso.qme"),
    },
    CuratedExample {
        id: "33_handler_smt_ex_falso",
        label: "[Must-Fail] 33: Handler Mutates Captured Var (E-SMT-Refuted)",
        kind: ExampleKind::Adversarial,
        path: "examples/adversarial/33_handler_smt_ex_falso.qme",
        summary: "Pre-invalidates handler-mutated captures across `provide` and `perform`, catching stale SMT refinement assumptions.",
        default_entry: None,
        default_int_arg: None,
        int_width: IntWidth::I64,
        expected_errors: &["E-SMT-Refuted", "E-SMT-RefinementFailed"],
        source: include_str!("../../../examples/adversarial/33_handler_smt_ex_falso.qme"),
    },
    CuratedExample {
        id: "34_handler_linear_capture_double_resume",
        label: "[Must-Fail] 34: Linear Capture & Double Resume (E-CFL-Violation)",
        kind: ExampleKind::Adversarial,
        path: "examples/adversarial/34_handler_linear_capture_double_resume.qme",
        summary: "Rejects capturing a `1 once` binding in a `Many` handler clause AND calling `resume(...)` twice in a `LinearOneShot` handler.",
        default_entry: None,
        default_int_arg: None,
        int_width: IntWidth::I64,
        expected_errors: &["E-Mode-Capture", "E-CFL-Violation"],
        source: include_str!("../../../examples/adversarial/34_handler_linear_capture_double_resume.qme"),
    },
    CuratedExample {
        id: "35_io_in_spec_obs_pure",
        label: "[Must-Fail] 35: IO in Spec / Obs_0 / Pure Fn (E-FireTriangle)",
        kind: ExampleKind::Adversarial,
        path: "examples/adversarial/35_io_in_spec_obs_pure.qme",
        summary: "Enforces the CBPV Fire Triangle and `Exec <= Prop_0 < Obs_0` isolation by rejecting `read_file`/`write_file` inside `spec`, `obs`, `defeq`, and pure functions.",
        default_entry: None,
        default_int_arg: None,
        int_width: IntWidth::I64,
        expected_errors: &["E-FireTriangle", "E-Obs0-Isolation", "E-Effect-Undeclared"],
        source: include_str!("../../../examples/adversarial/35_io_in_spec_obs_pure.qme"),
    },
    CuratedExample {
        id: "22_secret_branch_leak",
        label: "[Must-Fail] 22: Constant-Time Secret Branch (E-CT-SecretBranch)",
        kind: ExampleKind::Adversarial,
        path: "examples/adversarial/22_secret_branch_leak.qme",
        summary: "Statically rejects branching (`if`) on a `secret Int` without explicit `declassify_ct(...)` to prevent cryptographic timing side-channels.",
        default_entry: None,
        default_int_arg: None,
        int_width: IntWidth::I64,
        expected_errors: &["E-CT-SecretBranch"],
        source: include_str!("../../../examples/adversarial/22_secret_branch_leak.qme"),
    },
];

pub fn find_example(id: &str) -> &'static CuratedExample {
    CURATED_EXAMPLES
        .iter()
        .find(|ex| ex.id == id)
        .unwrap_or(&CURATED_EXAMPLES[0])
}
