//! An operation on an `Int` and a fixed-width integer uses the exact value of both (issue #40).

mod backends;

use backends::{Case, assert_all_right, cranelift, evaluated, program, rust};
use qme_core::codegen_rust::IntWidth;
use qme_core::lang::check_source;

const FIXED: [(&str, u32); 4] = [("U8", 8), ("U32", 32), ("U64", 64), ("Usize", 64)];
const COMPARISONS: [(&str, &str); 6] =
    [("eq", "=="), ("ne", "!="), ("lt", "<"), ("le", "<="), ("gt", ">"), ("ge", ">=")];

fn max(bits: u32) -> i128 {
    (1 << bits) - 1
}

fn max_int(width: IntWidth) -> i128 {
    if width == IntWidth::I64 { i128::from(i64::MAX) } else { i128::MAX }
}

fn holds(op: &str, a: i128, b: i128) -> bool {
    match op {
        "==" => a == b,
        "!=" => a != b,
        "<" => a < b,
        "<=" => a <= b,
        ">" => a > b,
        _ => a >= b,
    }
}

/// Values that look like a `bits`-bit value once the high bits or the sign are dropped.
fn ints(bits: u32, width: IntWidth) -> Vec<i128> {
    let m = max(bits);
    [-m - 1, -2, -1, 0, 1, 7, m - 1, m, m + 1, m + 2, m + 8, 1 << 62, max_int(width)]
        .into_iter()
        .filter(|n| (-1 << 62..=max_int(width)).contains(n))
        .collect()
}

#[track_caller]
fn check_everywhere(decls: &str, cases: &[Case], width: IntWidth, name: &str) {
    let src = program(decls, cases);
    assert_all_right(cases, "eval", &evaluated(&src));
    assert_all_right(cases, "cranelift", &cranelift(&src, width).expect("no trap"));
    assert_all_right(cases, "rust", &rust(&src, width, name).expect("no trap"));
}

#[test]
fn comparisons_are_exact() {
    let mut decls = String::new();
    for (ty, _) in FIXED {
        for (name, op) in COMPARISONS {
            decls += &format!(
                "fn {name}_{ty}(a: Int, b: {ty}) -> Bool {{ return a {op} b; }}
                 fn {name}_nat_{ty}(a: Nat, b: {ty}) -> Bool {{ return a {op} b; }}
                 fn {name}_rev_{ty}(b: {ty}, a: Int) -> Bool {{ return b {op} a; }}\n"
            );
        }
    }
    for width in [IntWidth::I64, IntWidth::I128] {
        let mut cases: Vec<Case> = Vec::new();
        for (ty, bits) in FIXED {
            for (name, op) in COMPARISONS {
                for a in ints(bits, width) {
                    for b in [0, 1, 7, max(bits)] {
                        cases.push((format!("{name}_{ty}({a}, {b})"), holds(op, a, b)));
                        cases.push((format!("{name}_rev_{ty}({b}, {a})"), holds(op, b, a)));
                        if a >= 0 {
                            cases.push((format!("{name}_nat_{ty}({a}, {b})"), holds(op, a, b)));
                        }
                    }
                }
            }
        }
        check_everywhere(&decls, &cases, width, "mixed_comparisons");
    }
}

/// A literal takes the type of the other side only if it is a value of that type.
#[test]
fn comparisons_with_literals_are_exact() {
    for width in [IntWidth::I64, IntWidth::I128] {
        let (mut decls, mut cases) = (String::new(), Vec::new());
        for (ty, bits) in [("U8", 8), ("U32", 32)] {
            for (i, n) in [-max(bits), -1, 0, 7, max(bits), max(bits) + 1, max(bits) + 8].iter().enumerate() {
                for (name, op) in COMPARISONS {
                    let f = format!("{name}_{ty}_{i}");
                    decls += &format!(
                        "fn {f}(b: {ty}) -> Bool {{ return b {op} {n}; }}
                         fn {f}_rev(b: {ty}) -> Bool {{ return {n} {op} b; }}\n"
                    );
                    for b in [0, 1, 7, max(bits)] {
                        cases.push((format!("{f}({b})"), holds(op, b, *n)));
                        cases.push((format!("{f}_rev({b})"), holds(op, *n, b)));
                    }
                }
            }
        }
        check_everywhere(&decls, &cases, width, "mixed_literals");
    }
}

/// `None` if the result needs more than 128 bits.
fn exact(op: &str, a: i128, b: i128) -> Option<i128> {
    Some(match op {
        "+" => a.checked_add(b)?,
        "-" => a - b,
        "*" => a.checked_mul(b)?,
        "/" => a / b,
        "%" => a % b,
        "&" => a & b,
        "|" => a | b,
        "^" => a ^ b,
        "<<" => a << b,
        _ => a >> b.min(127),
    })
}

/// The result has the fixed-width type, or for a shift the type of its left operand. It is exact if it fits, whatever the operands were.
#[test]
fn arithmetic_is_exact_or_traps() {
    const OPS: [(&str, &str); 10] = [
        ("add", "+"), ("sub", "-"), ("mul", "*"), ("div", "/"), ("rem", "%"),
        ("and", "&"), ("or", "|"), ("xor", "^"), ("shl", "<<"), ("shr", ">>"),
    ];
    let mut decls = String::new();
    for (ty, _) in FIXED {
        for (name, op) in OPS {
            // Only `-` can go below zero, and the checker wants a proof that it does not.
            let guard = if op == "-" { "if a < b { return 0; }" } else { "" };
            let back = if op == "-" { "if b < a { return 0; }" } else { "" };
            decls += &format!(
                "fn {name}_{ty}(a: Nat, b: {ty}) -> Int {{ {guard} return a {op} b; }}
                 fn {name}_rev_{ty}(b: {ty}, a: Nat) -> Int {{ {back} return b {op} a; }}\n"
            );
        }
    }
    let mut traps = Vec::new();
    for width in [IntWidth::I64, IntWidth::I128] {
        let mut cases: Vec<Case> = Vec::new();
        for (ty, bits) in FIXED {
            let m = max(bits);
            // Results are compared as `Int`.
            let largest = m.min(max_int(width));
            for (name, op) in OPS {
                for a in [0, 1, 2, 3, m / 2, m, m + 1, m + 8] {
                    for b in [1, 2, 7, m] {
                        if a > max_int(width) || (op == "<<" && (a > 8 || b > 7)) {
                            continue;
                        }
                        for (x, y, rev) in [(a, b, ""), (b, a, "rev_")] {
                            let skip = (matches!(op, "/" | "%") && y == 0)
                                || (op == "-" && x < y)
                                || (op == ">>" && y > 31)
                                || (op == "<<" && (x > 8 || y > 8));
                            if skip {
                                continue;
                            }
                            let Some(r) = exact(op, x, y) else { continue };
                            let call = format!("{name}_{rev}{ty}({x}, {y})");
                            let shifts_int = matches!(op, "<<" | ">>") && rev.is_empty();
                            if (0..=largest).contains(&r) || (shifts_int && r <= max_int(width)) {
                                cases.push((format!("{call} == {r}"), true));
                            } else if r > m && bits == 8 && traps.len() < 24 {
                                traps.push((call, width));
                            }
                        }
                    }
                }
            }
        }
        assert!(cases.len() > 500, "{}", cases.len());
        check_everywhere(&decls, &cases, width, "mixed_arithmetic");
    }
    assert_eq!(traps.len(), 24);
    for (i, (call, width)) in traps.iter().enumerate() {
        let src = program(&decls, &[(format!("{call} == 0"), true)]);
        for run in [cranelift(&src, *width), rust(&src, *width, &format!("mixed_trap_{i}"))] {
            assert!(run.as_ref().is_err_and(|e| e.contains("integer overflow")), "{call}: {run:?}");
        }
    }
}

/// Rust rejects the literal when `Int` has 64 bits.
#[test]
fn a_literal_may_be_larger_than_any_int() {
    let decls = "fn f(b: U8) -> Bool { return b < 9223372036854775808; }";
    let cases = [("f(7)".to_string(), true)];
    let src = program(decls, &cases);
    for width in [IntWidth::I64, IntWidth::I128] {
        assert_all_right(&cases, "cranelift", &cranelift(&src, width).expect("no trap"));
    }
}

/// Operands that need more bits than the result, and a shift by a fixed-width amount.
#[test]
fn a_narrow_result_does_not_narrow_the_operands() {
    let decls = "
fn below(b: U8) -> Bool { return b < 200 + 100; }
fn byte() -> U8 { return (200 + 100) / 2; }
fn shl(a: Int, k: U8) -> Int { return a << k; }
fn shr(a: Int, k: U64) -> Int { return a >> k; }
fn bit(k: U8) -> Int { return 1 << k; }
fn nested(a: Int, k: U8) -> Bool { return (a << k) < k; }
fn thousand(k: U8) -> Int { return 1000 >> k; }";
    let cases = [
        ("below(255)".to_string(), true),
        ("byte() == 150".to_string(), true),
        ("shl(263, 1) == 526".to_string(), true),
        ("shl(-3, 2) == -12".to_string(), true),
        ("shr(1000, 1) == 500".to_string(), true),
        ("shr(-8, 1) == -4".to_string(), true),
        ("nested(256, 1)".to_string(), false),
        ("nested(-1, 1)".to_string(), true),
        ("bit(40) == 1099511627776".to_string(), true),
        ("thousand(1) == 500".to_string(), true),
    ];
    for width in [IntWidth::I64, IntWidth::I128] {
        check_everywhere(decls, &cases, width, "mixed_operands");
    }
    // The checker used to give `a << k` the type of `k`, so 526 could pass for a `U8`.
    let src = "fn g(x: U8) -> Int { return x; } fn f(a: Nat, k: U8) -> Int { return g(a << k); }";
    let codes: Vec<_> = check_source(src).diagnostics.into_iter().map(|d| d.code).collect();
    assert_eq!(codes, ["E-Type-Mismatch"]);
}

/// The program from the issue: the solver proves that `cap` gets less than 100.
#[test]
fn a_proved_bound_holds_when_the_program_runs() {
    let decls = "
fn cap(x: { v: Int | v < 100 }) -> Int { return x; }
fn check(a: Int, b: U8) -> Int { if b < 100 && a < b { return cap(a); } return 0; }
fn at(t: local Array<Int, 3>, b: U8, k: U8) -> Int { if b < 2 && k < 2 { return t[b + k]; } return 0; }
fn count(a: Int, n: U8) -> Int { let mut c = 0; let mut i = a; while i < n { c = c + 1; i = i + 1; } return c; }";
    let cases = [
        ("check(256, 7) == 0".to_string(), true),
        ("check(6, 7) == 6".to_string(), true),
        ("at([5, 6, 7], 1, 1) == 7".to_string(), true),
        ("count(250, 7) == 0".to_string(), true),
        ("count(-3, 7) == 10".to_string(), true),
    ];
    for width in [IntWidth::I64, IntWidth::I128] {
        check_everywhere(decls, &cases, width, "mixed_contract");
    }
    let oob = "fn at(t: local Array<Int, 3>, b: U8, k: Nat) -> Int { return t[b + k]; }";
    let src = program(oob, &[("at([1, 2, 3], 1, 256) == 2".to_string(), true)]);
    for width in [IntWidth::I64, IntWidth::I128] {
        assert!(cranelift(&src, width).is_err());
        assert!(rust(&src, width, "mixed_index").is_err());
    }
}

/// Two different fixed-width types can be used with `<` and `|`, and may also differ in sign.
#[test]
fn two_fixed_widths_are_exact() {
    let decls = "
fn narrow(a: U32, b: U8) -> Bool { return a < b; }
fn wide(a: U64, b: U32) -> Bool { return a <= b; }
fn signed(a: I64, b: U64) -> Bool { return a < b; }
fn or(a: U32, b: U8) -> Int { return a | b; }
fn or_rev(a: U8, b: U32) -> Int { return a | b; }";
    let cases = [
        ("narrow(263, 8)".to_string(), false),
        ("narrow(7, 8)".to_string(), true),
        ("wide(4294967296, 0)".to_string(), false),
        ("wide(5, 5)".to_string(), true),
        ("signed(-1, 8)".to_string(), true),
        ("signed(9, 8)".to_string(), false),
        ("or(256, 1) == 257".to_string(), true),
        ("or_rev(1, 6) == 7".to_string(), true),
    ];
    for width in [IntWidth::I64, IntWidth::I128] {
        check_everywhere(decls, &cases, width, "mixed_fixed");
    }
}

/// The Rust backend does not compile a `match` on a fixed-width integer.
#[test]
fn a_pattern_outside_the_type_matches_nothing() {
    let decls = "fn f(b: U8) -> Int { return match b { 300 => 1, 44 => 2, _ => 3 }; }";
    let cases = [("f(44) == 2".to_string(), true), ("f(45) == 3".to_string(), true)];
    let src = program(decls, &cases);
    assert_all_right(&cases, "eval", &evaluated(&src));
    for width in [IntWidth::I64, IntWidth::I128] {
        assert_all_right(&cases, "cranelift", &cranelift(&src, width).expect("no trap"));
    }
}
