//! Zero-dependency lexer for `.qme` Rust+Sub-DSL files (`ADR-011`).
//!
//! Supports both `//` and `;` line comments (extracting `expect-error:` test directives),
//! nested `/* ... */` block comments, and exact 1-indexed `Span { line, col }`.

use crate::lang::ast::Span;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    Ident(String),
    Int(i128),
    FloatLit(String),
    StrLit(String),
    // Punctuation & Operators
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Comma,
    Semi,
    Colon,
    ColonColon,
    ColonEq,
    Dot,
    DotDot,
    DotDotEq,
    Hash,
    Pipe,
    Caret,
    Bang,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Amp,
    Shl,
    Shr,
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    EqEq,
    BangEq,
    AndAnd,
    OrOr,
    Arrow,
    FatArrow,
    PipeGt,
    Eof,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LexOutput {
    pub tokens: Vec<Token>,
    pub expected_errors: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LexError {
    pub message: String,
    pub span: Span,
}

impl std::fmt::Display for LexError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: lex error: {}", self.span, self.message)
    }
}

pub fn lex(source: &str) -> Result<LexOutput, LexError> {
    let bytes = source.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut col = 1usize;
    let mut tokens = Vec::new();
    let mut expected_errors = Vec::new();

    while i < len {
        let b = bytes[i];

        // Whitespace
        if b == b' ' || b == b'\t' || b == b'\r' {
            i += 1;
            col += 1;
            continue;
        }
        if b == b'\n' {
            i += 1;
            line += 1;
            col = 1;
            continue;
        }

        // `//` line comment (supports `// expect-error: ...`)
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            let start = i + 2;
            i += 2;
            col += 2;
            while i < len && bytes[i] != b'\n' {
                if let Some(ch) = source[i..].chars().next() {
                    i += ch.len_utf8();
                    col += 1;
                } else {
                    break;
                }
            }
            extract_expect_directive(&source[start..i], &mut expected_errors);
            continue;
        }

        // `;` line comment ONLY when followed by `expect-error:` or at start of line;
        // otherwise `;` is a statement terminator!
        // Note: `//` is standard Rust line comment; `; expect-error:` is also supported cleanly.
        if b == b';' && source[i + 1..].trim_start().starts_with("expect-error:") {
            let start = i + 1;
            i += 1;
            col += 1;
            while i < len && bytes[i] != b'\n' {
                if let Some(ch) = source[i..].chars().next() {
                    i += ch.len_utf8();
                    col += 1;
                } else {
                    break;
                }
            }
            extract_expect_directive(&source[start..i], &mut expected_errors);
            continue;
        }

        // Nested `/* ... */` block comment
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
            let start_span = Span { line, col };
            let mut depth = 1usize;
            i += 2;
            col += 2;
            while i < len && depth > 0 {
                if bytes[i] == b'\n' {
                    i += 1;
                    line += 1;
                    col = 1;
                } else if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                    col += 2;
                } else if i + 1 < len && bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                    col += 2;
                } else if let Some(ch) = source[i..].chars().next() {
                    i += ch.len_utf8();
                    col += 1;
                } else {
                    break;
                }
            }
            if depth > 0 {
                return Err(LexError {
                    message: "unterminated block comment".to_string(),
                    span: start_span,
                });
            }
            continue;
        }

        let span = Span { line, col };

        // Three-character operator: `..=`
        if b == b'.' && i + 2 < len && bytes[i + 1] == b'.' && bytes[i + 2] == b'=' {
            tokens.push(Token {
                kind: TokenKind::DotDotEq,
                span,
            });
            i += 3;
            col += 3;
            continue;
        }

        // Two-character operators
        if i + 1 < len {
            let two = (b, bytes[i + 1]);
            let matched = match two {
                (b'.', b'.') => Some(TokenKind::DotDot),
                (b':', b':') => Some(TokenKind::ColonColon),
                (b':', b'=') => Some(TokenKind::ColonEq),
                (b'<', b'<') => Some(TokenKind::Shl),
                (b'>', b'>') => Some(TokenKind::Shr),
                (b'<', b'=') => Some(TokenKind::Le),
                (b'>', b'=') => Some(TokenKind::Ge),
                (b'=', b'=') => Some(TokenKind::EqEq),
                (b'!', b'=') => Some(TokenKind::BangEq),
                (b'&', b'&') => Some(TokenKind::AndAnd),
                (b'|', b'|') => Some(TokenKind::OrOr),
                (b'|', b'>') => Some(TokenKind::PipeGt),
                (b'-', b'>') => Some(TokenKind::Arrow),
                (b'=', b'>') => Some(TokenKind::FatArrow),
                _ => None,
            };
            if let Some(kind) = matched {
                tokens.push(Token { kind, span });
                i += 2;
                col += 2;
                continue;
            }
        }

        // Single-character punctuation & operators
        let single = match b {
            b'(' => Some(TokenKind::LParen),
            b')' => Some(TokenKind::RParen),
            b'{' => Some(TokenKind::LBrace),
            b'}' => Some(TokenKind::RBrace),
            b'[' => Some(TokenKind::LBracket),
            b']' => Some(TokenKind::RBracket),
            b',' => Some(TokenKind::Comma),
            b';' => Some(TokenKind::Semi),
            b':' => Some(TokenKind::Colon),
            b'.' => Some(TokenKind::Dot),
            b'#' => Some(TokenKind::Hash),
            b'|' => Some(TokenKind::Pipe),
            b'^' => Some(TokenKind::Caret),
            b'!' => Some(TokenKind::Bang),
            b'+' => Some(TokenKind::Plus),
            b'-' => Some(TokenKind::Minus),
            b'*' => Some(TokenKind::Star),
            b'/' => Some(TokenKind::Slash),
            b'%' => Some(TokenKind::Percent),
            b'&' => Some(TokenKind::Amp),
            b'<' => Some(TokenKind::Lt),
            b'>' => Some(TokenKind::Gt),
            b'=' => Some(TokenKind::Eq),
            _ => None,
        };
        if let Some(kind) = single {
            tokens.push(Token { kind, span });
            i += 1;
            col += 1;
            continue;
        }

        // Integer or IEEE-754 Float literal (supports `0x...` hex, `_` digit separators,
        // fractional digits `3.14`, and scientific notation `1.0e-9`, `4.84143144246472090e+00`)
        if b.is_ascii_digit() {
            let start = i;
            if b == b'0' && i + 1 < len && (bytes[i + 1] == b'x' || bytes[i + 1] == b'X') {
                i += 2;
                col += 2;
                let hex_start = i;
                while i < len && (bytes[i].is_ascii_hexdigit() || bytes[i] == b'_') {
                    i += 1;
                    col += 1;
                }
                let cleaned: String = source[hex_start..i].chars().filter(|&c| c != '_').collect();
                let val = i128::from_str_radix(&cleaned, 16).map_err(|_| LexError {
                    message: format!("invalid hex literal `{}`", &source[start..i]),
                    span,
                })?;
                tokens.push(Token {
                    kind: TokenKind::Int(val),
                    span,
                });
                continue;
            }

            while i < len && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                i += 1;
                col += 1;
            }

            let mut is_float = false;
            // Fractional part `.digits` (must be followed by an ASCII digit so `0..10` and `0.foo` stay intact)
            if i + 1 < len && bytes[i] == b'.' && bytes[i + 1].is_ascii_digit() {
                is_float = true;
                i += 1;
                col += 1;
                while i < len && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                    i += 1;
                    col += 1;
                }
            }
            // Optional scientific exponent `(e|E)[+|-]?digits`
            if i < len && (bytes[i] == b'e' || bytes[i] == b'E') {
                let mut exp_pos = i + 1;
                if exp_pos < len && (bytes[exp_pos] == b'+' || bytes[exp_pos] == b'-') {
                    exp_pos += 1;
                }
                if exp_pos < len && bytes[exp_pos].is_ascii_digit() {
                    is_float = true;
                    let delta = exp_pos - i;
                    i = exp_pos;
                    col += delta;
                    while i < len && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                        i += 1;
                        col += 1;
                    }
                }
            }

            let cleaned: String = source[start..i].chars().filter(|&c| c != '_').collect();
            if is_float {
                cleaned.parse::<f64>().map_err(|_| LexError {
                    message: format!("invalid float literal `{}`", &source[start..i]),
                    span,
                })?;
                tokens.push(Token {
                    kind: TokenKind::FloatLit(cleaned),
                    span,
                });
            } else {
                let val = cleaned.parse::<i128>().map_err(|_| LexError {
                    message: format!("invalid integer literal `{}`", &source[start..i]),
                    span,
                })?;
                tokens.push(Token {
                    kind: TokenKind::Int(val),
                    span,
                });
            }
            continue;
        }

        // Identifier / keyword (ASCII ident + `_` + trailing `'`)
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < len
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'\'')
            {
                i += 1;
                col += 1;
            }
            tokens.push(Token {
                kind: TokenKind::Ident(source[start..i].to_string()),
                span,
            });
            continue;
        }

        // String literal `"..."` with escape sequences (`\n`, `\t`, `\r`, `\"`, `\\`, `\0`).
        // Still forbidden inside `spec`, `invariant`, `witness`, and `proof` (`E-Spec-StringLogic`).
        if b == b'"' {
            i += 1;
            col += 1;
            let mut out = String::new();
            let mut terminated = false;
            while i < len {
                let ch = source[i..].chars().next().expect("valid UTF-8 char");
                let ch_len = ch.len_utf8();
                if ch == '"' {
                    i += 1;
                    col += 1;
                    terminated = true;
                    break;
                }
                if ch == '\n' {
                    return Err(LexError {
                        message: "unterminated string literal (unescaped newline)".to_string(),
                        span,
                    });
                }
                if ch == '\\' {
                    i += 1;
                    col += 1;
                    if i >= len {
                        return Err(LexError {
                            message: "unterminated escape sequence in string literal".to_string(),
                            span,
                        });
                    }
                    let esc = source[i..].chars().next().expect("valid UTF-8 escape char");
                    let esc_len = esc.len_utf8();
                    match esc {
                        'n' => out.push('\n'),
                        't' => out.push('\t'),
                        'r' => out.push('\r'),
                        '"' => out.push('"'),
                        '\\' => out.push('\\'),
                        '0' => out.push('\0'),
                        other => {
                            return Err(LexError {
                                message: format!("unknown string escape `\\{other}`"),
                                span: Span { line, col },
                            });
                        }
                    }
                    i += esc_len;
                    col += 1;
                } else {
                    out.push(ch);
                    i += ch_len;
                    col += 1;
                }
            }
            if !terminated {
                return Err(LexError {
                    message: "unterminated string literal".to_string(),
                    span,
                });
            }
            tokens.push(Token {
                kind: TokenKind::StrLit(out),
                span,
            });
            continue;
        }

        return Err(LexError {
            message: format!("unexpected character `{}`", b as char),
            span,
        });
    }

    tokens.push(Token {
        kind: TokenKind::Eof,
        span: Span { line, col },
    });

    Ok(LexOutput {
        tokens,
        expected_errors,
    })
}

fn extract_expect_directive(comment: &str, out: &mut Vec<String>) {
    let trimmed = comment.trim();
    if let Some(rest) = trimmed.strip_prefix("expect-error:") {
        let code = rest.trim();
        if !code.is_empty() {
            out.push(code.to_string());
        }
    }
}
