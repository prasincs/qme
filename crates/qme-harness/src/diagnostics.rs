//! Rust-Style Caret Source Diagnostics for Core-QME (`#![forbid(unsafe_code)]`).
//!
//! Renders structured [`Diagnostic`] and [`ParseError`] values with aligned source gutters,
//! token-aware caret underlines (`^`), multi-digit line alignment, safe fallback on
//! missing/out-of-bounds spans (`0:0`), and actionable category help hints.

#![forbid(unsafe_code)]

use qme_core::lang::{Diagnostic, ParseError};
use std::fmt::Write as _;

/// Returns an actionable category help hint for a Core-QME diagnostic error code.
pub fn help_for_code(code: &str) -> Option<&'static str> {
    match code {
        // SMT refinement & bounds checks (`E-SMT-*`)
        "E-SMT-Refuted" => Some(
            "the oxiz LIA SMT solver found a counterexample refuting this obligation; strengthen preconditions/invariants or fix the expression",
        ),
        "E-SMT-BoundsViolation" => Some(
            "array index could not be proved within `0 <= idx < len`; add a branch/loop guard or refine the index variable",
        ),
        "E-SMT-RefinementFailed" => Some(
            "refinement predicate was not discharged by the proof-carrying oxiz SMT kernel; add an explicit guard or `proof { assert ...; }`",
        ),
        "E-SMT-Unproved" => Some(
            "SMT solver returned Unknown/timeout (fail-closed); simplify nonlinear terms to linear integer arithmetic (LIA) or add intermediate `proof { assert ...; }` lemmas",
        ),

        // 3-axis OxCaml mode discipline (`E-Mode-*`, `E-Local-Escape`)
        "E-Mode-Capture" => Some(
            "OxCaml mode discipline forbids capturing `once` or `unique` bindings inside a `many` closure or handler clause; move ownership inside the scope or relax to `aliased`/`many`",
        ),
        "E-Mode-AliasedMutation" => Some(
            "in-place mutation requires a `unique` binding; avoid aliasing before mutating or take the parameter as `unique`",
        ),
        "E-Mode-BorrowFrozen" => Some(
            "cannot mutate or consume a binding while an active alias/borrow is live; finish reading the borrow first",
        ),
        "E-Mode-UniqueAlias" => Some(
            "cannot create an additional alias to a `unique` binding while it is still used uniquely; move ownership instead",
        ),
        "E-Local-Escape" => Some(
            "a `local` region-bound value cannot escape its lexical `region` or be returned to a `global` caller",
        ),

        // QTT 5-point semiring linearity (`E-QTT-*`)
        "E-QTT-Linearity" => Some(
            "QTT grade `1` / `once` bindings may be consumed at most once along each path; remove duplicate uses or widen the grade to `omega`",
        ),
        "E-QTT-LinearDrop" => Some(
            "QTT grade `1` (or `Rel`) bindings must be consumed before scope exit (and discharged via `defer` on abortive paths)",
        ),
        "E-QTT-LinearLoop" => Some(
            "a linear (`1`/`once`) binding cannot be consumed inside a loop body that may execute multiple times; thread ownership or consume outside the loop",
        ),
        "E-QTT-ModeCoupling" => Some(
            "QTT grade and 3-axis OxCaml mode qualifiers are incompatible; align grade (`0`, `1`, `Aff`, `Rel`, `omega`) with mode (`unique`/`aliased`, `once`/`many`)",
        ),
        "E-QTT-ZeroLeak" => Some(
            "grade-0 (`0` / `Prop_0` / `Obs_0`) values are erased before runtime and cannot flow into `Exec` computations",
        ),

        // Control-Flow Linearity (`E-CFL-*`)
        "E-CFL-Violation" => Some(
            "Control-Flow Linearity (`F°_eff`) requires `LinearOneShot` handlers to call `resume(...)` at most once and requires lexical `defer` discharge for `once` handles across abortive exits",
        ),
        "E-CFL-MultishotSideEffect" => Some(
            "multishot continuations (`Multishot`) cannot execute with live `unique`/`once` handles or non-repeatable side effects",
        ),

        // Constant-time `secret` discipline (`E-CT-*`)
        "E-CT-SecretBranch" => Some(
            "constant-time discipline forbids branching (`if`/`while`/`match`) on `secret` values; use branchless arithmetic or `ct_select(...)`",
        ),
        "E-CT-SecretIndex" => Some(
            "constant-time discipline forbids indexing memory/arrays with a `secret` offset; avoid secret-dependent addresses",
        ),
        "E-CT-SecretFlow" => Some(
            "a `secret` value can only go where `secret` is declared; mark the parameter, result or field `secret`, or release the value with `declassify_ct(...)`",
        ),
        "E-CT-VarTimeOp" => Some(
            "variable-time operations (such as `/`, `%`, `str_eq`, or `==` on strings, arrays and tuples) are forbidden on `secret` values; use constant-time arithmetic or `ct_eq(...)`",
        ),

        // CBPV Fire Triangle & Grade-0 Obs_0 isolation
        "E-FireTriangle" => Some(
            "CBPV Fire Triangle forbids effectful or non-terminating computations in `Prop_0` (`spec`, `proof`, `invariant`, `ensures`, `witness`, dependent indices); restrict to pure terminating values",
        ),
        "E-Obs0-Isolation" => Some(
            "Grade-0 `obs { ... }` blocks (`Obs_0`) must remain strictly observational with zero runtime effects, mutation, or dataflow back into `Exec`/`Prop_0`",
        ),

        // Verified Semantic Zoom (`E-Zoom-*`)
        "E-Zoom-NoLaunder" => Some(
            "Semantic Zoom liveness badges compose by meet (`TI < TS < LIVE`) and cannot be laundered upward; supply a liveness/termination witness or use the weaker badge",
        ),
        "E-Zoom-OnceCollapse" => Some(
            "Asymmetric Mode Collapse lets `unique` collapse freely, but `once` obligations must be preserved or lexically discharged (`defer`) before collapse",
        ),
        "E-Zoom-EffectCollapse" => Some(
            "only context-local handled effects may collapse across a Semantic Zoom layer; unhandled public effects must remain visible",
        ),
        "E-Zoom-Witness" | "E-Zoom-Glue" => Some(
            "provide a valid pure Event-B gluing `witness` expression connecting concrete and abstract layer variables",
        ),

        // Other frontend diagnostics
        "E-Parse" => Some(
            "check syntax near the highlighted token (missing `;`, delimiter, type annotation, or unexpected keyword)",
        ),
        "E-Type-Mismatch" => Some(
            "align the expression type (including `Nat` vs `Int`, unsigned widths, or refinement bounds) with the expected type",
        ),
        "E-Match-NonExhaustive" => Some(
            "add `match` arms covering every remaining enum variant or a wildcard `_` pattern",
        ),
        "E-754" => Some(
            "IEEE-754 floats are disallowed inside `Prop_0` specs/proofs because NaN and rounding break algebraic equational laws",
        ),
        "E-Spec-StringLogic" => Some(
            "specifications must use first-class parsed `Prop_0` AST expressions instead of string literals",
        ),

        // Prefix fallbacks for category families
        other if other.starts_with("E-SMT-") => Some(
            "SMT refinement obligation failed fail-closed verification in the proof-carrying oxiz kernel; add preconditions or simplify to LIA",
        ),
        other if other.starts_with("E-Mode-") => Some(
            "check the 3-axis OxCaml mode qualifiers (`unique`/`aliased`, `once`/`many`, `local`/`global`) on this binding and its consumers",
        ),
        other if other.starts_with("E-QTT-") => Some(
            "verify QTT 5-point semiring usage counts (`0`, `1`, `Aff`, `Rel`, `omega`) across all control-flow paths",
        ),
        other if other.starts_with("E-CFL-") => Some(
            "check effect Control-Flow Linearity (`LinearOneShot`, `AffineAbort`, `Multishot`) and ensure linear handles are discharged with `defer`",
        ),
        other if other.starts_with("E-CT-") => Some(
            "remove secret-dependent control flow, memory indexing, or variable-time arithmetic to preserve constant-time execution",
        ),
        other if other.starts_with("E-Zoom-") => Some(
            "verify the Semantic Zoom layer ordering (`L0 <= L1 <= L2 <= L3`), liveness badge (`TI`/`TS`/`LIVE`), Event-B witness, and WET closure",
        ),
        other if other.starts_with("E-Effect-") => Some(
            "declare required effects on the function signature (`! EffectName`) or install a matching lexical `provide ... with { ... } in { ... }` handler",
        ),
        other if other.starts_with("E-Comptime-") => Some(
            "`comptime fn` definitions must be pure and terminate within bounded evaluation steps",
        ),
        _ => None,
    }
}

/// Renders a single Core-QME [`Diagnostic`] in Rust-style caret format.
///
/// Handles 1-indexed `Span { line, col }`, multi-digit line number gutter alignment,
/// tab expansion, Unicode characters, and out-of-bounds / `0:0` spans without panicking.
pub fn render_diagnostic(filename: &str, source: &str, diag: &Diagnostic) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "error[{}]: {}", diag.code, diag.message);

    let lines: Vec<&str> = source.lines().collect();
    let help = help_for_code(&diag.code);

    // Trailing newline before EOF puts `E-Parse` at `lines.len() + 1`; clamp to the
    // last source line's end-of-line column so users see the actual source snippet + caret.
    let eof_clamped =
        diag.code == "E-Parse" && !lines.is_empty() && diag.span.line == lines.len() + 1;

    if !eof_clamped && (diag.span.line == 0 || lines.is_empty() || diag.span.line > lines.len()) {
        if diag.span.line == 0 && diag.span.col == 0 {
            let _ = writeln!(out, " --> {filename}");
        } else {
            let _ = writeln!(out, " --> {filename}:{}:{}", diag.span.line, diag.span.col);
        }
        let _ = writeln!(out, "  |");
        if diag.span.line > lines.len() && !lines.is_empty() {
            let _ = writeln!(
                out,
                "  = note: span line {} is past end of file ({} line(s))",
                diag.span.line,
                lines.len()
            );
        }
        if let Some(hint) = help {
            let _ = writeln!(out, "  = help: {hint}");
        }
        return out.trim_end_matches('\n').to_string();
    }

    let line_num = if eof_clamped {
        lines.len()
    } else {
        diag.span.line
    };
    let raw_line = lines[line_num - 1].trim_end_matches('\r');
    let chars: Vec<char> = raw_line.chars().collect();

    // Gracefully handle EOF clamp and `col == 0` without panicking.
    let (display_col, start_idx) = if eof_clamped {
        (chars.len() + 1, chars.len())
    } else if diag.span.col == 0 {
        let first_non_ws = chars.iter().position(|c| !c.is_whitespace()).unwrap_or(0);
        (first_non_ws + 1, first_non_ws)
    } else {
        let idx = (diag.span.col - 1).min(chars.len());
        (diag.span.col, idx)
    };

    let gutter_width = line_num.to_string().len();
    let arrow_pad = " ".repeat(gutter_width);
    let bar_pad = " ".repeat(gutter_width + 1);

    let display_line = expand_tabs(&chars);
    let caret_offset = visual_column_offset(&chars, start_idx);
    let caret_len = token_caret_width(&chars, start_idx);

    let _ = writeln!(out, "{arrow_pad}--> {filename}:{line_num}:{display_col}");
    let _ = writeln!(out, "{bar_pad}|");
    let _ = writeln!(out, "{line_num:>gutter_width$} | {display_line}");
    let _ = writeln!(
        out,
        "{bar_pad}| {}{}",
        " ".repeat(caret_offset),
        "^".repeat(caret_len)
    );
    let _ = writeln!(out, "{bar_pad}|");
    if let Some(hint) = help {
        let _ = writeln!(out, "{bar_pad}= help: {hint}");
    }

    out.trim_end_matches('\n').to_string()
}

/// Renders a [`ParseError`] in Rust-style caret format using code `E-Parse`.
pub fn render_parse_error(filename: &str, source: &str, err: &ParseError) -> String {
    let diag = Diagnostic {
        code: "E-Parse".to_string(),
        message: err.message.clone(),
        span: err.span,
    };
    render_diagnostic(filename, source, &diag)
}

/// Renders a slice of diagnostics separated by blank lines, followed by a concise abort footer.
pub fn render_diagnostics(filename: &str, source: &str, diagnostics: &[Diagnostic]) -> String {
    if diagnostics.is_empty() {
        return String::new();
    }
    let mut rendered: Vec<String> = diagnostics
        .iter()
        .map(|d| render_diagnostic(filename, source, d))
        .collect();
    let plural = if diagnostics.len() == 1 {
        "error"
    } else {
        "errors"
    };
    rendered.push(format!(
        "error: aborting due to {} previous {plural}",
        diagnostics.len()
    ));
    rendered.join("\n\n")
}

fn expand_tabs(chars: &[char]) -> String {
    let mut s = String::with_capacity(chars.len());
    for &ch in chars {
        if ch == '\t' {
            s.push_str("    ");
        } else {
            s.push(ch);
        }
    }
    s
}

fn visual_column_offset(chars: &[char], char_idx: usize) -> usize {
    chars
        .iter()
        .take(char_idx)
        .map(|&ch| if ch == '\t' { 4 } else { 1 })
        .sum()
}

fn token_caret_width(chars: &[char], start_idx: usize) -> usize {
    let Some(&first) = chars.get(start_idx) else {
        return 1;
    };

    if first == '\t' {
        return 4;
    }

    if first.is_alphanumeric() || first == '_' {
        let mut len = 1;
        while let Some(&c) = chars.get(start_idx + len) {
            if c.is_alphanumeric() || c == '_' {
                len += 1;
            } else {
                break;
            }
        }
        return len;
    }

    if first == '-'
        && let Some(&next) = chars.get(start_idx + 1)
    {
        if next.is_ascii_digit() {
            let mut len = 2;
            while let Some(&c) = chars.get(start_idx + len) {
                if c.is_ascii_digit() || c == '_' {
                    len += 1;
                } else {
                    break;
                }
            }
            return len;
        }
        if next == '>' {
            return 2;
        }
    }

    if let Some(&next) = chars.get(start_idx + 1) {
        let pair = (first, next);
        if matches!(
            pair,
            ('=', '=')
                | ('!', '=')
                | ('<', '=')
                | ('>', '=')
                | ('&', '&')
                | ('|', '|')
                | ('|', '>')
                | ('.', '.')
                | (':', ':')
                | ('=', '>')
        ) {
            return 2;
        }
    }

    if first == '"' {
        let mut len = 1;
        while let Some(&c) = chars.get(start_idx + len) {
            len += 1;
            if c == '"' || len >= 40 {
                break;
            }
        }
        return len;
    }

    1
}

#[cfg(test)]
mod tests {
    use super::*;
    use qme_core::lang::Span;

    #[test]
    fn renders_single_digit_line_with_aligned_gutter_and_help() {
        let src = "fn demo() -> Int {\n  let x: Nat = -1;\n  return x;\n}\n";
        let diag = Diagnostic {
            code: "E-Type-Mismatch".to_string(),
            message: "signed Int cannot narrow into Nat".to_string(),
            span: Span { line: 2, col: 16 },
        };
        let rendered = render_diagnostic("demo.qme", src, &diag);
        assert!(rendered.contains("error[E-Type-Mismatch]: signed Int cannot narrow into Nat"));
        assert!(rendered.contains(" --> demo.qme:2:16"));
        assert!(rendered.contains("2 |   let x: Nat = -1;"));
        assert!(rendered.contains("  |                ^^"));
        assert!(rendered.contains("  = help: "));
    }

    #[test]
    fn renders_multi_digit_line_with_aligned_gutter() {
        let mut src = String::new();
        for i in 1..=14 {
            src.push_str(&format!("// line {i}\n"));
        }
        src.push_str("      let a: Int = resume(x + lin);\n");
        let diag = Diagnostic {
            code: "E-Mode-Capture".to_string(),
            message: "cannot capture `1 once` binding `lin` in `many` handler".to_string(),
            span: Span { line: 15, col: 31 },
        };
        let rendered = render_diagnostic("test.qme", &src, &diag);
        assert!(rendered.contains("  --> test.qme:15:31"));
        assert!(rendered.contains("   |\n15 |       let a: Int = resume(x + lin);"));
        assert!(rendered.contains("   |                               ^^^"));
        assert!(rendered.contains("   = help: "));
    }

    #[test]
    fn handles_zero_span_and_oob_span_without_panicking() {
        let src = "fn a() -> Int { return 1; }\n";
        let zero = Diagnostic {
            code: "E-Zoom-Chain".to_string(),
            message: "broken zoom chain".to_string(),
            span: Span { line: 0, col: 0 },
        };
        let r0 = render_diagnostic("z.qme", src, &zero);
        assert!(r0.contains("error[E-Zoom-Chain]: broken zoom chain"));
        assert!(r0.contains(" --> z.qme"));
        assert!(r0.contains("  = help: "));

        let oob = Diagnostic {
            code: "E-SMT-Refuted".to_string(),
            message: "refuted".to_string(),
            span: Span { line: 99, col: 5 },
        };
        let roob = render_diagnostic("z.qme", src, &oob);
        assert!(roob.contains(" --> z.qme:99:5"));
        assert!(roob.contains("past end of file"));
    }

    #[test]
    fn clamps_eof_parse_error_to_last_source_line_eol() {
        let src = "fn unclosed() -> Int {\n  return 1;\n";
        let err = ParseError {
            message: "expected `}` at end of block".to_string(),
            span: Span { line: 3, col: 1 },
        };
        let rendered = render_parse_error("eof.qme", src, &err);
        assert!(rendered.contains("error[E-Parse]: expected `}` at end of block"));
        assert!(rendered.contains(" --> eof.qme:2:12"), "rendered:\n{rendered}");
        assert!(rendered.contains("2 |   return 1;"), "rendered:\n{rendered}");
        assert!(rendered.contains("  |            ^"), "rendered:\n{rendered}");
        assert!(!rendered.contains("past end of file"), "rendered:\n{rendered}");
    }

    #[test]
    fn covers_all_required_help_categories() {
        for code in [
            "E-SMT-Refuted",
            "E-Mode-Capture",
            "E-QTT-Linearity",
            "E-CFL-Violation",
            "E-CT-SecretBranch",
            "E-FireTriangle",
            "E-Obs0-Isolation",
            "E-Zoom-NoLaunder",
        ] {
            assert!(
                help_for_code(code).is_some(),
                "expected category help for {code}"
            );
        }
    }
}
