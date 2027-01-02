//! Pure-Rust `.qme` Syntax Highlighter Powered Directly by `qme_core::lang::lexer::lex`.
//!
//! Zero JavaScript highlighter dependencies! Preserves every byte of the input text
//! (including whitespace, comments, and multi-byte UTF-8/emoji characters) so it works
//! safely both as a live synchronized editor backdrop and for read-only code previews.

#![forbid(unsafe_code)]

use qme_core::lang::lexer::{TokenKind, lex};
use std::fmt::Write as _;

/// Escapes HTML special characters for safe embedding inside `<pre><code>...</code></pre>`.
pub fn escape_html(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 16);
    for ch in s.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            _ => out.push(ch),
        }
    }
    out
}

/// Splits prose containing inline `` `code` `` spans into `(is_code, segment)` pairs
/// so Leptos views render real `<code>` elements instead of raw backticks.
pub fn split_inline_code(text: &str) -> Vec<(bool, String)> {
    let mut segments = Vec::new();
    let mut rest = text;
    while let Some(open) = rest.find('`') {
        if open > 0 {
            segments.push((false, rest[..open].to_string()));
        }
        let after_open = &rest[open + 1..];
        if let Some(close) = after_open.find('`') {
            segments.push((true, after_open[..close].to_string()));
            rest = &after_open[close + 1..];
        } else {
            // Unmatched trailing backtick — emit verbatim as plain text.
            segments.push((false, rest[open..].to_string()));
            return segments;
        }
    }
    if !rest.is_empty() {
        segments.push((false, rest.to_string()));
    }
    segments
}

/// Renders `.qme` source into HTML `<span>` tokens using `qme_core::lang::lexer::lex`.
///
/// UTF-8 safe: converts 1-based Unicode character columns via `char_indices()` and clamps
/// every slice boundary to a valid UTF-8 char boundary so non-ASCII strings/comments never panic.
pub fn highlight_qme_html(source: &str) -> String {
    let line_starts = compute_line_starts(source);
    let mut out = String::with_capacity(source.len() * 2 + 64);

    match lex(source) {
        Ok(lex_out) => {
            let mut cursor = 0usize;
            for tok in &lex_out.tokens {
                if matches!(tok.kind, TokenKind::Eof) {
                    break;
                }
                let Some(start) =
                    span_to_byte_offset(source, &line_starts, tok.span.line, tok.span.col)
                else {
                    continue;
                };
                if start < cursor || start >= source.len() || !source.is_char_boundary(start) {
                    continue;
                }
                let end = clamp_char_boundary(
                    source,
                    token_end_offset(source, start, &tok.kind).max(start),
                );
                if end <= start || !source.is_char_boundary(end) {
                    continue;
                }
                if start > cursor {
                    emit_gap_with_comments(&source[cursor..start], &mut out);
                }
                let text = &source[start..end];
                let class = classify_token(&tok.kind);
                write_span(&mut out, class, text);
                cursor = end;
            }
            if cursor < source.len() && source.is_char_boundary(cursor) {
                emit_gap_with_comments(&source[cursor..], &mut out);
            }
        }
        Err(_) => {
            // Graceful mid-edit fallback (e.g., unclosed string/comment while typing).
            emit_fallback_highlight(source, &mut out);
        }
    }

    // Trailing space keeps `<pre>` height aligned with `<textarea>` when source ends with `\n`.
    if source.ends_with('\n') {
        out.push(' ');
    }
    out
}

fn compute_line_starts(source: &str) -> Vec<usize> {
    let mut starts = vec![0usize];
    for (idx, b) in source.bytes().enumerate() {
        if b == b'\n' {
            starts.push(idx + 1);
        }
    }
    starts
}

/// Converts a 1-indexed `(line, col)` Unicode character span into an exact UTF-8 byte offset.
fn span_to_byte_offset(
    source: &str,
    line_starts: &[usize],
    line: usize,
    col: usize,
) -> Option<usize> {
    let line_idx = line.checked_sub(1)?;
    let line_start = *line_starts.get(line_idx)?;
    let line_end = line_starts
        .get(line_idx + 1)
        .copied()
        .unwrap_or(source.len());
    let line_str = source.get(line_start..line_end)?;
    let col_idx = col.checked_sub(1)?;
    let (rel_byte, _) = line_str.char_indices().nth(col_idx)?;
    let offset = line_start.saturating_add(rel_byte);
    if offset <= source.len() && source.is_char_boundary(offset) {
        Some(offset)
    } else {
        None
    }
}

/// Rounds `idx` upward to the nearest valid UTF-8 character boundary within `source`.
fn clamp_char_boundary(source: &str, idx: usize) -> usize {
    let mut pos = idx.min(source.len());
    while pos < source.len() && !source.is_char_boundary(pos) {
        pos += 1;
    }
    pos
}

fn token_end_offset(source: &str, start: usize, kind: &TokenKind) -> usize {
    let bytes = source.as_bytes();
    let len = bytes.len();
    match kind {
        TokenKind::Ident(s) => clamp_char_boundary(source, start.saturating_add(s.len())),
        TokenKind::FloatLit(s) => clamp_char_boundary(source, start.saturating_add(s.len())),
        TokenKind::StrLit(_) => {
            let mut i = start;
            if i < len && bytes[i] == b'"' {
                i += 1;
                while i < len {
                    if bytes[i] == b'\\' && i + 1 < len {
                        i += 2;
                        continue;
                    }
                    if bytes[i] == b'"' {
                        i += 1;
                        break;
                    }
                    i += 1;
                }
            }
            clamp_char_boundary(source, i)
        }
        TokenKind::Int(_) => {
            let mut i = start;
            if i + 1 < len && bytes[i] == b'0' && matches!(bytes[i + 1], b'x' | b'X' | b'b' | b'B')
            {
                i += 2;
                while i < len && (bytes[i].is_ascii_hexdigit() || bytes[i] == b'_') {
                    i += 1;
                }
            } else {
                while i < len && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                    i += 1;
                }
            }
            clamp_char_boundary(source, i)
        }
        TokenKind::ColonColon
        | TokenKind::ColonEq
        | TokenKind::DotDot
        | TokenKind::Shl
        | TokenKind::Shr
        | TokenKind::Le
        | TokenKind::Ge
        | TokenKind::EqEq
        | TokenKind::BangEq
        | TokenKind::AndAnd
        | TokenKind::OrOr
        | TokenKind::Arrow
        | TokenKind::FatArrow
        | TokenKind::PipeGt => clamp_char_boundary(source, start.saturating_add(2)),
        TokenKind::DotDotEq => clamp_char_boundary(source, start.saturating_add(3)),
        TokenKind::LParen
        | TokenKind::RParen
        | TokenKind::LBrace
        | TokenKind::RBrace
        | TokenKind::LBracket
        | TokenKind::RBracket
        | TokenKind::Comma
        | TokenKind::Semi
        | TokenKind::Colon
        | TokenKind::Dot
        | TokenKind::Hash
        | TokenKind::Pipe
        | TokenKind::Caret
        | TokenKind::Bang
        | TokenKind::Plus
        | TokenKind::Minus
        | TokenKind::Star
        | TokenKind::Slash
        | TokenKind::Percent
        | TokenKind::Amp
        | TokenKind::Lt
        | TokenKind::Gt
        | TokenKind::Eq => clamp_char_boundary(source, start.saturating_add(1)),
        // Non-exhaustive wildcard: safe if new TokenKind variants are added concurrently!
        _ => {
            let mut i = start;
            if i < len && source.is_char_boundary(i) {
                let first = source[i..].chars().next().map_or(1, char::len_utf8);
                i += first;
            }
            clamp_char_boundary(source, i)
        }
    }
}

fn classify_token(kind: &TokenKind) -> &'static str {
    match kind {
        TokenKind::Ident(ident) => classify_ident(ident),
        TokenKind::Int(_) | TokenKind::FloatLit(_) => "tok-num",
        TokenKind::StrLit(_) => "tok-str",
        TokenKind::PipeGt => "tok-lazy",
        TokenKind::Hash => "tok-verify",
        TokenKind::Arrow
        | TokenKind::FatArrow
        | TokenKind::ColonColon
        | TokenKind::ColonEq
        | TokenKind::Bang
        | TokenKind::Le
        | TokenKind::Ge
        | TokenKind::EqEq
        | TokenKind::BangEq
        | TokenKind::AndAnd
        | TokenKind::OrOr => "tok-op",
        _ => "tok-punct",
    }
}

fn classify_ident(ident: &str) -> &'static str {
    match ident {
        // Core control & declarations
        "fn" | "let" | "mut" | "return" | "if" | "else" | "for" | "in" | "while" | "loop"
        | "break" | "continue" | "match" | "struct" | "enum" | "pub" | "comptime" | "extern"
        | "type" | "as" | "true" | "false" | "where" | "region" => "tok-kw",

        // OxCaml 3-axis modes & QTT 5-point semiring grades
        "unique" | "aliased" | "once" | "many" | "local" | "global" | "Aff" | "Rel" | "omega"
        | "pure" => "tok-mode",

        // Constant-time secrecy
        "secret" | "declassify_ct" | "ct_eq" | "select_ct" => "tok-secret",

        // Modal lexical effects & Control-Flow Linearity
        "effect" | "op" | "provide" | "with" | "perform" | "resume" | "defer"
        | "LinearOneShot" | "AbortiveOneShot" | "Multishot" | "Cap" | "IO" => "tok-effect",

        // Functional & Lazy extensions + fused streams
        "lazy" | "force" | "Lazy" | "Stream" | "range" | "filter" | "map" | "take" | "fold"
        | "sum" => "tok-lazy",

        // Formal verification, SMT, Semantic Zoom, & Grade-0 Obs_0
        "spec" | "predicate" | "proof" | "assert" | "defeq" | "decreases" | "requires"
        | "ensures" | "zoom" | "zoom_chain" | "witness" | "invariant" | "collapse" | "mode"
        | "obs" | "probe" | "diagram" | "TS" | "TI" | "LIVE" | "sequential_bounded"
        | "context_local" | "lexical_defer" | "layers" => "tok-verify",

        // Builtin types
        "Int" | "Nat" | "Float" | "U8" | "U32" | "U64" | "I64" | "Usize" | "Bool" | "String"
        | "Array" | "Vec" | "Seq" | "Unit" => "tok-type",

        // User-defined UpperCamelCase types/constructors vs regular identifiers
        other => {
            if other.chars().next().is_some_and(char::is_uppercase) {
                "tok-type"
            } else {
                "tok-ident"
            }
        }
    }
}

/// Emits whitespace and comments (`// ...`, `/* ... */`) within a non-token gap.
fn emit_gap_with_comments(gap: &str, out: &mut String) {
    let bytes = gap.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut plain_start = 0usize;

    while i < len {
        if bytes[i] == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            if i > plain_start {
                out.push_str(&escape_html(&gap[plain_start..i]));
            }
            let c_start = i;
            i += 2;
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            write_span(out, "tok-comment", &gap[c_start..i]);
            plain_start = i;
            continue;
        }
        if bytes[i] == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
            if i > plain_start {
                out.push_str(&escape_html(&gap[plain_start..i]));
            }
            let c_start = i;
            i += 2;
            let mut depth = 1usize;
            while i < len && depth > 0 {
                if bytes[i] == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                } else if bytes[i] == b'*' && i + 1 < len && bytes[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            write_span(out, "tok-comment", &gap[c_start..i]);
            plain_start = i;
            continue;
        }
        i += 1;
    }

    if plain_start < len {
        out.push_str(&escape_html(&gap[plain_start..]));
    }
}

/// Simple safe scanner used only when `lex()` returns `Err` mid-keystroke.
fn emit_fallback_highlight(source: &str, out: &mut String) {
    for line in source.split_inclusive('\n') {
        let trimmed = line.trim_start();
        if trimmed.starts_with("//") {
            let lead = line.len() - trimmed.len();
            out.push_str(&escape_html(&line[..lead]));
            write_span(out, "tok-comment", trimmed);
        } else {
            out.push_str(&escape_html(line));
        }
    }
}

fn write_span(out: &mut String, class: &str, text: &str) {
    if class == "tok-ident" || class == "tok-punct" {
        out.push_str(&escape_html(text));
    } else {
        let _ = write!(out, "<span class=\"{class}\">{}</span>", escape_html(text));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::examples::CURATED_EXAMPLES;

    #[test]
    fn highlights_keywords_modes_effects_verify_and_comments() {
        let src = r#"// QME test
effect Yield : LinearOneShot { op step(x: secret Int) -> Int }
fn demo(buf: 1 unique Array<Int, 4>) -> Int ! Yield {
  obs { #probe(buf); }
  proof { assert 1 == 1; }
  return range(0, 10) |> map(|x| x + 1) |> sum;
}
"#;
        let html = highlight_qme_html(src);
        assert!(html.contains("class=\"tok-comment\""));
        assert!(html.contains("class=\"tok-effect\""));
        assert!(html.contains("class=\"tok-secret\""));
        assert!(html.contains("class=\"tok-mode\""));
        assert!(html.contains("class=\"tok-verify\""));
        assert!(html.contains("class=\"tok-lazy\""));
        assert!(html.contains("class=\"tok-type\""));
        assert!(html.contains("class=\"tok-num\""));
    }

    #[test]
    fn highlights_multibyte_utf8_strings_and_emoji_comments_without_panicking() {
        // Exact Roast #6 item 7 reproducer that previously panicked on char-vs-byte slicing!
        let repro = r#"fn f() -> Int {
  let s: String = "ééééééé"; /*🔥*/let x: Int = 1;
  // नेपाली 🚀 comment with multi-byte UTF-8
  let y: String = "नमस्ते 🌍"; let z: Int = x + 2;
  return z;
}
"#;
        let html = highlight_qme_html(repro);
        assert!(html.contains("ééééééé"));
        assert!(html.contains("🔥"));
        assert!(html.contains("नेपाली 🚀"));
        assert!(html.contains("नमस्ते 🌍"));
        assert!(html.contains("<span class=\"tok-kw\">let</span>"));
        assert!(html.contains("<span class=\"tok-type\">Int</span>"));
    }

    #[test]
    fn split_inline_code_parses_backtick_segments_cleanly() {
        let segs = split_inline_code("Run `qme check` on `async_channel_l3.qme` today.");
        assert_eq!(
            segs,
            vec![
                (false, "Run ".to_string()),
                (true, "qme check".to_string()),
                (false, " on ".to_string()),
                (true, "async_channel_l3.qme".to_string()),
                (false, " today.".to_string()),
            ]
        );
    }

    #[test]
    fn highlights_all_curated_examples_without_panicking() {
        for ex in CURATED_EXAMPLES {
            let html = highlight_qme_html(ex.source);
            assert!(
                !html.is_empty(),
                "empty highlight output for example `{}`",
                ex.id
            );
        }
    }
}
