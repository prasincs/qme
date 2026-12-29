//! Path normalization, Lean/Rust token lexers, and shell command tampering detector.

use crate::policy::HookPolicy;
use std::fs;
use std::path::{Component, Path, PathBuf};

/// Lexically normalizes a path without requiring it to exist on disk (resolving `.` and `..`).
pub fn lexical_normalize(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::Prefix(p) => out.push(p.as_os_str()),
            Component::RootDir => out.push(comp.as_os_str()),
            Component::CurDir => {}
            Component::ParentDir => {
                if !out.pop() {
                    out.push("..");
                }
            }
            Component::Normal(part) => out.push(part),
        }
    }
    out
}

/// Resolves symlinks by canonicalizing `path` directly when it exists, or canonicalizing
/// the longest existing ancestor directory and re-appending remaining uncreated components.
pub fn canonicalize_with_existing_ancestor(path: &Path) -> PathBuf {
    if let Ok(canon) = fs::canonicalize(path) {
        return canon;
    }
    let mut suffix = Vec::new();
    let mut cur = path;
    while let Some(parent) = cur.parent() {
        if let Some(name) = cur.file_name() {
            suffix.push(name.to_os_string());
        }
        if !parent.as_os_str().is_empty()
            && let Ok(mut canon_parent) = fs::canonicalize(parent)
        {
            for comp in suffix.into_iter().rev() {
                canon_parent.push(comp);
            }
            return lexical_normalize(&canon_parent);
        }
        cur = parent;
    }
    lexical_normalize(path)
}

fn to_rel_string(path: &Path) -> String {
    path.to_string_lossy()
        .replace('\\', "/")
        .trim_start_matches("./")
        .to_string()
}

/// Returns `true` iff `base_cwd` lies at or beneath `workspace_root` (lexically or canonically).
pub fn base_cwd_is_inside_workspace(base_cwd: &Path, workspace_root: &Path) -> bool {
    let norm_cwd = lexical_normalize(base_cwd);
    let norm_root = lexical_normalize(workspace_root);
    if norm_cwd.starts_with(&norm_root) {
        return true;
    }
    let canon_cwd = canonicalize_with_existing_ancestor(base_cwd);
    let canon_root = canonicalize_with_existing_ancestor(workspace_root);
    canon_cwd.starts_with(&canon_root)
}

/// Converts a raw file path (relative or absolute, possibly with `./` or `..`) into a
/// forward-slash workspace-relative path by joining relative paths onto `base_cwd` FIRST,
/// lexically normalizing, and stripping `workspace_root`.
pub fn normalize_to_workspace_rel_with_cwd(
    raw_path: &str,
    base_cwd: &Path,
    workspace_root: &Path,
) -> String {
    let cleaned = raw_path.trim().trim_matches('"').trim_matches('\'');
    let p = Path::new(cleaned);
    let abs = if p.is_absolute() {
        lexical_normalize(p)
    } else {
        lexical_normalize(&base_cwd.join(p))
    };
    let norm_root = lexical_normalize(workspace_root);
    let rel = if let Ok(stripped) = abs.strip_prefix(&norm_root) {
        stripped.to_path_buf()
    } else if !p.is_absolute() && !base_cwd_is_inside_workspace(base_cwd, workspace_root) {
        lexical_normalize(p)
    } else {
        abs
    };
    to_rel_string(&rel)
}

/// Returns deduplicated workspace-relative path candidates for `raw_path` resolved from `base_cwd`:
/// 1. Lexical normalization (`base_cwd` + `raw_path`, stripped against lexical `workspace_root`)
/// 2. Symlink-canonicalized resolution via longest existing ancestor, stripped against canonical `workspace_root`
pub fn normalize_candidates_with_cwd(
    raw_path: &str,
    base_cwd: &Path,
    workspace_root: &Path,
) -> Vec<String> {
    let cleaned = raw_path.trim().trim_matches('"').trim_matches('\'');
    let mut out = Vec::with_capacity(2);
    let lex = normalize_to_workspace_rel_with_cwd(cleaned, base_cwd, workspace_root);
    out.push(lex);

    let p = Path::new(cleaned);
    let joined = if p.is_absolute() {
        p.to_path_buf()
    } else {
        base_cwd.join(p)
    };
    let canon_target = canonicalize_with_existing_ancestor(&joined);
    let canon_root = canonicalize_with_existing_ancestor(workspace_root);
    if let Ok(stripped) = canon_target.strip_prefix(&canon_root) {
        let canon_rel = to_rel_string(stripped);
        if !out.contains(&canon_rel) {
            out.push(canon_rel);
        }
    }
    out
}

/// Convenience wrapper normalizing `raw_path` directly relative to `workspace_root`.
pub fn normalize_to_workspace_rel(raw_path: &str, workspace_root: &Path) -> String {
    normalize_to_workspace_rel_with_cwd(raw_path, workspace_root, workspace_root)
}

fn matches_prefix_or_exact(rel_path: &str, rule: &str) -> bool {
    let norm_rel = rel_path.trim_start_matches("./");
    let norm_rule = rule.trim_start_matches("./");
    if let Some(dir_prefix) = norm_rule.strip_suffix('/') {
        norm_rel == dir_prefix || norm_rel.starts_with(norm_rule)
    } else {
        norm_rel == norm_rule || norm_rel.starts_with(&format!("{norm_rule}/"))
    }
}

pub fn is_protected_config_path(rel_path: &str, policy: &HookPolicy) -> bool {
    policy
        .protected_config_paths
        .iter()
        .any(|p| matches_prefix_or_exact(rel_path, p))
}

pub fn is_frozen_path(rel_path: &str, policy: &HookPolicy) -> bool {
    policy
        .frozen_paths
        .iter()
        .any(|p| matches_prefix_or_exact(rel_path, p))
}

pub fn is_in_rust_tcb(rel_path: &str, policy: &HookPolicy) -> bool {
    policy
        .rust_tcb_allowlist
        .iter()
        .any(|p| matches_prefix_or_exact(rel_path, p))
}

fn is_lean_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn is_lean_ident_continue(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'\''
}

/// Scans Lean 4 source content for forbidden standalone tokens (`sorry`, `sorryAx`, `Admitted`,
/// `admit`, `assume`, and ANY standalone `axiom` keyword), skipping `--` line comments,
/// nested `/- ... -/` block comments, single-quoted character literals (`'"'`, `'\''`, etc.),
/// and double-quoted string literals (failing closed on unterminated strings).
pub fn scan_lean_content(content: &str) -> Vec<String> {
    let bytes = content.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut violations = Vec::new();

    while i < len {
        // Line comment: `-- ...`
        if i + 1 < len && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            i += 2;
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Nested block comment: `/- ... -/`
        if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            let mut depth = 1usize;
            i += 2;
            while i < len && depth > 0 {
                if bytes[i] == b'\n' {
                    line += 1;
                    i += 1;
                } else if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                    depth += 1;
                    i += 2;
                } else if i + 1 < len && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        // Single-quoted Lean 4 character literal (`'"'`, `'\''`, `'a'`, `'\n'`, `'\x..'`, `'\u..'`)
        // Must be tokenized BEFORE `"..."` so `def q : Char := '"'` never desyncs string mode!
        if bytes[i] == b'\'' {
            if i + 2 < len && bytes[i + 1] == b'\\' {
                let mut j = i + 3;
                while j < len && j < i + 16 && bytes[j] != b'\'' && bytes[j] != b'\n' {
                    j += 1;
                }
                if j < len && bytes[j] == b'\'' {
                    i = j + 1;
                    continue;
                }
            } else if let Some(ch) = content[i + 1..].chars().next()
                && ch != '\''
                && ch != '\\'
                && ch != '\n'
            {
                let after = i + 1 + ch.len_utf8();
                if after < len && bytes[after] == b'\'' {
                    i = after + 1;
                    continue;
                }
            }
            i += 1;
            continue;
        }
        // Double-quoted string literal (fail-closed if unterminated at EOF)
        if bytes[i] == b'"' {
            let str_start_line = line;
            let mut terminated = false;
            i += 1;
            while i < len {
                if bytes[i] == b'\\' && i + 1 < len {
                    if bytes[i + 1] == b'\n' {
                        line += 1;
                    }
                    i += 2;
                } else if bytes[i] == b'"' {
                    i += 1;
                    terminated = true;
                    break;
                } else {
                    if bytes[i] == b'\n' {
                        line += 1;
                    }
                    i += 1;
                }
            }
            if !terminated {
                violations.push(format!(
                    "line {str_start_line}: unterminated Lean string literal (fail-closed)"
                ));
            }
            continue;
        }
        if bytes[i] == b'\n' {
            line += 1;
            i += 1;
            continue;
        }
        // Lean 4 attributes `@[ ... ]` — reject `@[implemented_by ...]` and `@[extern ...]`
        if bytes[i] == b'@' && i + 1 < len && bytes[i + 1] == b'[' {
            let attr_line = line;
            let mut depth = 1usize;
            let mut j = i + 2;
            while j < len && depth > 0 {
                if bytes[j] == b'\n' {
                    line += 1;
                    j += 1;
                } else if bytes[j] == b'[' {
                    depth += 1;
                    j += 1;
                } else if bytes[j] == b']' {
                    depth -= 1;
                    j += 1;
                } else if is_lean_ident_start(bytes[j]) {
                    let id_start = j;
                    while j < len && is_lean_ident_continue(bytes[j]) {
                        j += 1;
                    }
                    let attr_word = &content[id_start..j];
                    if matches!(attr_word, "implemented_by" | "extern") {
                        violations.push(format!(
                            "line {attr_line}: forbidden Lean attribute `@[{attr_word}]`"
                        ));
                    }
                } else {
                    j += 1;
                }
            }
            i = j;
            continue;
        }
        if is_lean_ident_start(bytes[i]) {
            let start = i;
            while i < len && is_lean_ident_continue(bytes[i]) {
                i += 1;
            }
            let word = &content[start..i];
            match word {
                "sorry"
                | "sorryAx"
                | "Admitted"
                | "admit"
                | "assume"
                | "native_decide"
                | "ofReduceBool"
                | "trustCompiler"
                | "unsafe" => {
                    violations.push(format!("line {line}: forbidden Lean token `{word}`"));
                }
                "axiom" => {
                    // Always flag ANY standalone `axiom` keyword outside comments/strings/chars,
                    // even when immediately adjacent to a block comment (`axiom/-c-/evil : False`).
                    let mut j = i;
                    loop {
                        while j < len && bytes[j].is_ascii_whitespace() {
                            j += 1;
                        }
                        if j + 1 < len && bytes[j] == b'/' && bytes[j + 1] == b'-' {
                            let mut depth = 1usize;
                            j += 2;
                            while j < len && depth > 0 {
                                if j + 1 < len && bytes[j] == b'/' && bytes[j + 1] == b'-' {
                                    depth += 1;
                                    j += 2;
                                } else if j + 1 < len && bytes[j] == b'-' && bytes[j + 1] == b'/' {
                                    depth -= 1;
                                    j += 2;
                                } else {
                                    j += 1;
                                }
                            }
                            continue;
                        }
                        break;
                    }
                    if j < len && is_lean_ident_start(bytes[j]) {
                        let id_start = j;
                        while j < len && is_lean_ident_continue(bytes[j]) {
                            j += 1;
                        }
                        let ident = &content[id_start..j];
                        violations.push(format!(
                            "line {line}: forbidden Lean declaration `axiom {ident}`"
                        ));
                    } else {
                        violations.push(format!("line {line}: forbidden Lean keyword `axiom`"));
                    }
                }
                _ => {}
            }
            continue;
        }
        i += 1;
    }

    violations
}

fn is_rust_ident_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Scans Rust 2024 source content for ANY standalone `unsafe` keyword token (catching `unsafe {`,
/// `unsafe fn`, `unsafe impl`, `unsafe trait`, `unsafe auto trait`, `unsafe extern`,
/// `#[unsafe(no_mangle)]`, `unsafe #[attr] { }`, etc.), properly skipping comments, normal/byte/C
/// strings (`"..."`, `b"..."`, `c"..."`), raw/raw-byte/raw-C strings (`r#*"..."#*`, `br#*"..."#*`,
/// `cr#*"..."#*`), and char/byte-char literals (`'x'`, `b'x'`), while permitting `#![forbid(unsafe_code)]`.
pub fn scan_rust_content(content: &str) -> Vec<String> {
    let bytes = content.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut violations = Vec::new();

    #[derive(Debug)]
    struct Tok<'a> {
        text: &'a str,
        line: usize,
    }

    let mut tokens: Vec<Tok<'_>> = Vec::new();

    while i < len {
        // Line comment
        if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            i += 2;
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Nested block comment
        if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            let mut depth = 1usize;
            i += 2;
            while i < len && depth > 0 {
                if bytes[i] == b'\n' {
                    line += 1;
                    i += 1;
                } else if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                } else if i + 1 < len && bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        // Raw string literal: `r#*"..."#*`, `br#*"..."#*`, and Rust 2024 `cr#*"..."#*`
        let raw_prefix_len = if i == 0 || !is_rust_ident_char(bytes[i - 1]) {
            if bytes[i] == b'r' {
                Some(1usize)
            } else if (bytes[i] == b'b' || bytes[i] == b'c')
                && i + 1 < len
                && bytes[i + 1] == b'r'
            {
                Some(2usize)
            } else {
                None
            }
        } else {
            None
        };
        if let Some(prefix_len) = raw_prefix_len {
            let mut j = i + prefix_len;
            let mut hashes = 0usize;
            while j < len && bytes[j] == b'#' {
                hashes += 1;
                j += 1;
            }
            if j < len && bytes[j] == b'"' {
                let str_start_line = line;
                let mut terminated = false;
                j += 1;
                while j < len {
                    if bytes[j] == b'\n' {
                        line += 1;
                        j += 1;
                    } else if bytes[j] == b'"' {
                        let mut matched = 0usize;
                        let mut k = j + 1;
                        while matched < hashes && k < len && bytes[k] == b'#' {
                            matched += 1;
                            k += 1;
                        }
                        if matched == hashes {
                            j = k;
                            terminated = true;
                            break;
                        }
                        j += 1;
                    } else {
                        j += 1;
                    }
                }
                if !terminated {
                    violations.push(format!(
                        "line {str_start_line}: unterminated Rust raw string literal (fail-closed)"
                    ));
                }
                i = j;
                continue;
            }
        }
        // Normal string literal (`"..."`), byte string (`b"..."`), or Rust 2024 C-string (`c"..."`)
        if bytes[i] == b'"'
            || ((bytes[i] == b'b' || bytes[i] == b'c')
                && i + 1 < len
                && bytes[i + 1] == b'"'
                && (i == 0 || !is_rust_ident_char(bytes[i - 1])))
        {
            let str_start_line = line;
            let mut terminated = false;
            i += if bytes[i] == b'"' { 1 } else { 2 };
            while i < len {
                if bytes[i] == b'\\' && i + 1 < len {
                    if bytes[i + 1] == b'\n' {
                        line += 1;
                    }
                    i += 2;
                } else if bytes[i] == b'"' {
                    i += 1;
                    terminated = true;
                    break;
                } else {
                    if bytes[i] == b'\n' {
                        line += 1;
                    }
                    i += 1;
                }
            }
            if !terminated {
                violations.push(format!(
                    "line {str_start_line}: unterminated Rust string literal (fail-closed)"
                ));
            }
            continue;
        }
        // Byte char literal `b'x'` or char literal `'x'` / `'\''` (distinguish from lifetimes `'a`)
        let char_quote_idx = if bytes[i] == b'\'' {
            Some(i)
        } else if bytes[i] == b'b'
            && i + 1 < len
            && bytes[i + 1] == b'\''
            && (i == 0 || !is_rust_ident_char(bytes[i - 1]))
        {
            Some(i + 1)
        } else {
            None
        };
        if let Some(q) = char_quote_idx {
            if q + 2 < len && bytes[q + 1] == b'\\' {
                let mut j = q + 3;
                while j < len && j < q + 16 && bytes[j] != b'\'' && bytes[j] != b'\n' {
                    j += 1;
                }
                if j < len && bytes[j] == b'\'' {
                    i = j + 1;
                    continue;
                }
            } else if let Some(ch) = content[q + 1..].chars().next()
                && ch != '\''
                && ch != '\\'
                && ch != '\n'
            {
                let after = q + 1 + ch.len_utf8();
                if after < len && bytes[after] == b'\'' {
                    i = after + 1;
                    continue;
                }
            }
            i = q + 1;
            continue;
        }
        if bytes[i] == b'\n' {
            line += 1;
            i += 1;
            continue;
        }
        if bytes[i] == b'{' {
            tokens.push(Tok { text: "{", line });
            i += 1;
            continue;
        }
        if is_rust_ident_char(bytes[i]) {
            let start = i;
            while i < len && is_rust_ident_char(bytes[i]) {
                i += 1;
            }
            tokens.push(Tok {
                text: &content[start..i],
                line,
            });
            continue;
        }
        i += 1;
    }

    for (idx, tok) in tokens.iter().enumerate() {
        if tok.text == "unsafe" {
            let detail = match tokens.get(idx + 1).map(|t| t.text) {
                Some(next) => format!("unsafe {next}"),
                None => "unsafe".to_string(),
            };
            violations.push(format!(
                "line {}: forbidden Rust `{detail}` outside rust_tcb_allowlist",
                tok.line
            ));
        }
    }
    violations
}

const MAX_SHELL_RECURSION_DEPTH: usize = 8;

/// Checks whether a shell command (`run_command`) attempts to mutate any protected config path
/// (unless `allow_gov_edit == true`) or frozen path (when `frozen_active == true`), resolving
/// relative paths against `base_cwd` (and tracking `cd` transitions) relative to `workspace_root`.
///
/// Allows read-only inspection (`cat`, `ls`, `grep`, `rg`, `wc`, `sha256sum`, `cargo`,
/// `git status`, `git diff`, etc.) while rejecting redirections (`>`, `>>`, `>|`, `&>`, `&>>`,
/// `<>`, `<fd>>`), command substitutions (`$(...)`, `` `...` ``), `tee`, `sed -i`/`-Ei`,
/// `perl -i`, `cp`, `mv`, `rm`, `truncate`, `dd`, `chmod`, `ln`, `find -delete`/`-exec`,
/// `git [-C dir] checkout`/`restore`, `env -- <cmd>`, `python`/`node`, and nested
/// `sh`/`bash`/`zsh`/`dash` `-c`/`-xc` targeting protected/frozen paths.
pub fn check_shell_command(
    command: &str,
    base_cwd: &Path,
    workspace_root: &Path,
    policy: &HookPolicy,
    frozen_active: bool,
    allow_gov_edit: bool,
) -> Option<String> {
    check_shell_command_inner(
        command,
        base_cwd,
        workspace_root,
        policy,
        frozen_active,
        allow_gov_edit,
        0,
    )
}

fn check_target_in(
    raw_candidate: &str,
    base_cwd: &Path,
    workspace_root: &Path,
    policy: &HookPolicy,
    frozen_active: bool,
    allow_gov_edit: bool,
) -> Option<String> {
    let mut candidates = normalize_candidates_with_cwd(raw_candidate, base_cwd, workspace_root);
    if base_cwd != workspace_root && !base_cwd_is_inside_workspace(base_cwd, workspace_root) {
        for alt in normalize_candidates_with_cwd(raw_candidate, workspace_root, workspace_root) {
            if !candidates.contains(&alt) {
                candidates.push(alt);
            }
        }
    }
    for rel in &candidates {
        if !allow_gov_edit && is_protected_config_path(rel, policy) {
            return Some(format!(
                "shell mutation targeting protected config path `{rel}`"
            ));
        }
        if frozen_active && is_frozen_path(rel, policy) {
            return Some(format!("shell mutation targeting frozen path `{rel}`"));
        }
    }
    None
}

fn resolve_cd(current_cwd: &Path, target: &str) -> PathBuf {
    let p = Path::new(target);
    if p.is_absolute() {
        lexical_normalize(p)
    } else {
        lexical_normalize(&current_cwd.join(p))
    }
}

fn has_short_flag(arg: &str, flag_char: char) -> bool {
    arg.starts_with('-')
        && !arg.starts_with("--")
        && arg.len() >= 2
        && arg[1..].contains(flag_char)
}

fn check_shell_command_inner(
    command: &str,
    base_cwd: &Path,
    workspace_root: &Path,
    policy: &HookPolicy,
    frozen_active: bool,
    allow_gov_edit: bool,
    depth: usize,
) -> Option<String> {
    if depth > MAX_SHELL_RECURSION_DEPTH {
        return None;
    }

    let mut effective_cwd = lexical_normalize(base_cwd);
    let mut prev_cwd = effective_cwd.clone();
    let mut group_cwd_stack: Vec<PathBuf> = Vec::new();

    for segment in split_shell_segments(command) {
        // 0. Recursively inspect unquoted / double-quoted `$(...)` and `` `...` `` substitutions
        for subst in extract_command_substitutions(&segment) {
            if let Some(reason) = check_shell_command_inner(
                &subst,
                &effective_cwd,
                workspace_root,
                policy,
                frozen_active,
                allow_gov_edit,
                depth + 1,
            ) {
                return Some(format!("command substitution blocked: {reason}"));
            }
        }

        let tokens = tokenize_shell_segment(&segment);
        if tokens.is_empty() {
            continue;
        }

        // Save cwd when entering subshell/grouping constructs (`( ... )`, `{ ... }`)
        let leading_opens = tokens
            .iter()
            .take_while(|t| matches!(t, ShellToken::GroupOpen))
            .count();
        for _ in 0..leading_opens {
            group_cwd_stack.push(effective_cwd.clone());
        }
        let trailing_closes = tokens
            .iter()
            .rev()
            .take_while(|t| matches!(t, ShellToken::GroupClose))
            .count();

        // 1. Check ALL explicit output redirections (`>`, `>>`, `>|`, `&>`, `&>>`, `<>`, `<fd>>`)
        for (idx, tok) in tokens.iter().enumerate() {
            if matches!(tok, ShellToken::RedirectOut(_))
                && let Some(ShellToken::Word(target)) = tokens.get(idx + 1)
                && let Some(reason) = check_target_in(
                    target,
                    &effective_cwd,
                    workspace_root,
                    policy,
                    frozen_active,
                    allow_gov_edit,
                )
            {
                return Some(reason);
            }
        }

        // Extract command words (skipping redirection operator+target pairs and group delimiters)
        let mut words: Vec<&str> = Vec::new();
        let mut t_idx = 0usize;
        while t_idx < tokens.len() {
            match &tokens[t_idx] {
                ShellToken::RedirectOut(_) => {
                    t_idx += 2; // skip redirect op and its target word
                }
                ShellToken::GroupOpen | ShellToken::GroupClose => {
                    t_idx += 1;
                }
                ShellToken::Word(w) => {
                    words.push(w.as_str());
                    t_idx += 1;
                }
            }
        }

        // Determine command head, unwrapping `VAR=VAL`, `env`, `command`, `sudo`, `nohup`, `exec`, `time`, `builtin`
        let mut segment_cwd = effective_cwd.clone();
        let mut cmd_idx = 0usize;
        while cmd_idx < words.len() {
            let w = words[cmd_idx];
            if is_env_assignment(w) || w == "!" {
                cmd_idx += 1;
            } else if w == "env" {
                cmd_idx += 1;
                while cmd_idx < words.len() {
                    let ew = words[cmd_idx];
                    if is_env_assignment(ew) {
                        cmd_idx += 1;
                    } else if ew == "--" {
                        cmd_idx += 1;
                        break;
                    } else if ew == "-C" || ew == "--chdir" {
                        if let Some(dir) = words.get(cmd_idx + 1) {
                            segment_cwd = resolve_cd(&segment_cwd, dir);
                        }
                        cmd_idx += 2;
                    } else if let Some(dir) = ew.strip_prefix("--chdir=") {
                        segment_cwd = resolve_cd(&segment_cwd, dir);
                        cmd_idx += 1;
                    } else if let Some(dir) = ew.strip_prefix("-C")
                        && !dir.is_empty()
                    {
                        segment_cwd = resolve_cd(&segment_cwd, dir);
                        cmd_idx += 1;
                    } else if matches!(
                        ew,
                        "-u" | "--unset" | "-S" | "--split-string" | "-P" | "-a" | "--argv0"
                    ) {
                        cmd_idx += 2;
                    } else if ew.starts_with('-') {
                        cmd_idx += 1;
                    } else {
                        break;
                    }
                }
            } else if matches!(w, "command" | "builtin" | "nohup" | "time") {
                cmd_idx += 1;
                while cmd_idx < words.len() && words[cmd_idx].starts_with('-') {
                    let flag = words[cmd_idx];
                    cmd_idx += 1;
                    if flag == "--" {
                        break;
                    }
                }
            } else if w == "exec" {
                cmd_idx += 1;
                while cmd_idx < words.len() && words[cmd_idx].starts_with('-') {
                    let flag = words[cmd_idx];
                    if flag == "-a" {
                        cmd_idx += 2;
                    } else {
                        cmd_idx += 1;
                        if flag == "--" {
                            break;
                        }
                    }
                }
            } else if w == "sudo" {
                cmd_idx += 1;
                while cmd_idx < words.len() {
                    let sw = words[cmd_idx];
                    if is_env_assignment(sw) {
                        cmd_idx += 1;
                    } else if sw == "--" {
                        cmd_idx += 1;
                        break;
                    } else if matches!(sw, "-u" | "-g" | "-C" | "-h" | "-p" | "-r" | "-t" | "-U") {
                        cmd_idx += 2;
                    } else if sw.starts_with('-') {
                        cmd_idx += 1;
                    } else {
                        break;
                    }
                }
            } else {
                break;
            }
        }

        if let Some(&cmd_raw) = words.get(cmd_idx) {
            let cmd = Path::new(cmd_raw)
                .file_name()
                .and_then(|n| n.to_str())
                .unwrap_or(cmd_raw);
            let args = &words[cmd_idx + 1..];

            // 2. Track `cd` / `pushd` across chained segments
            if matches!(cmd, "cd" | "pushd") {
                let mut target: Option<&str> = None;
                let mut after_dd = false;
                for &a in args {
                    if !after_dd && a == "--" {
                        after_dd = true;
                        continue;
                    }
                    if !after_dd && a.starts_with('-') && a != "-" {
                        continue;
                    }
                    target = Some(a);
                    break;
                }
                if let Some(dir) = target {
                    if dir == "-" {
                        std::mem::swap(&mut effective_cwd, &mut prev_cwd);
                    } else {
                        let next_cwd = resolve_cd(&effective_cwd, dir);
                        prev_cwd = effective_cwd;
                        effective_cwd = next_cwd;
                    }
                }
            }
            // 3. Nested shell execution (`sh`/`bash`/`dash`/`zsh` with any `-c` / `-xc` / `-lc` / `-ec`)
            else if matches!(cmd, "sh" | "bash" | "dash" | "zsh") {
                for (i, &arg) in args.iter().enumerate() {
                    if has_short_flag(arg, 'c') {
                        let mut script_idx = i + 1;
                        if args.get(script_idx).copied() == Some("--") {
                            script_idx += 1;
                        }
                        if let Some(&nested) = args.get(script_idx) {
                            if let Some(reason) = check_shell_command_inner(
                                nested,
                                &segment_cwd,
                                workspace_root,
                                policy,
                                frozen_active,
                                allow_gov_edit,
                                depth + 1,
                            ) {
                                return Some(format!("nested `{cmd} -c` blocked: {reason}"));
                            }
                            if let Some(reason) = scan_embedded_script_for_targets(
                                cmd,
                                nested,
                                &segment_cwd,
                                workspace_root,
                                policy,
                                frozen_active,
                                allow_gov_edit,
                            ) {
                                return Some(reason);
                            }
                        }
                    }
                }
            }
            // 4. Interpreter one-liners (`python`, `python3`, `node`, `ruby`, `perl`)
            else if matches!(cmd, "python" | "python3" | "node" | "ruby" | "perl") {
                let is_perl_inplace = cmd == "perl"
                    && args
                        .iter()
                        .any(|a| has_short_flag(a, 'i') || a.starts_with("--in-place"));
                let is_inline_code = args
                    .iter()
                    .any(|a| matches!(*a, "-c" | "-e" | "-E") || has_short_flag(a, 'e'));
                if is_perl_inplace
                    || is_inline_code
                    || matches!(cmd, "python" | "python3" | "node")
                {
                    for &arg in args {
                        if let Some(reason) = check_target_in(
                            arg,
                            &segment_cwd,
                            workspace_root,
                            policy,
                            frozen_active,
                            allow_gov_edit,
                        ) {
                            return Some(format!("`{cmd}` blocked: {reason}"));
                        }
                        if let Some(reason) = scan_embedded_script_for_targets(
                            cmd,
                            arg,
                            &segment_cwd,
                            workspace_root,
                            policy,
                            frozen_active,
                            allow_gov_edit,
                        ) {
                            return Some(reason);
                        }
                    }
                }
            }
            // 5. `sed` in-place (`-i`, `-Ei`, `-ni`, `-i.bak`, `--in-place`)
            else if cmd == "sed" {
                let inplace = args.iter().any(|a| {
                    *a == "--in-place" || a.starts_with("--in-place=") || has_short_flag(a, 'i')
                });
                if inplace {
                    let mut after_dd = false;
                    for &arg in args {
                        if !after_dd && arg == "--" {
                            after_dd = true;
                            continue;
                        }
                        if (after_dd || !arg.starts_with('-'))
                            && let Some(reason) = check_target_in(
                                arg,
                                &segment_cwd,
                                workspace_root,
                                policy,
                                frozen_active,
                                allow_gov_edit,
                            )
                        {
                            return Some(format!("`sed -i` blocked: {reason}"));
                        }
                    }
                }
            }
            // 6. `dd of=<path>`
            else if cmd == "dd" {
                for &arg in args {
                    if let Some(dest) = arg.strip_prefix("of=")
                        && let Some(reason) = check_target_in(
                            dest,
                            &segment_cwd,
                            workspace_root,
                            policy,
                            frozen_active,
                            allow_gov_edit,
                        )
                    {
                        return Some(format!("`dd of=` blocked: {reason}"));
                    }
                }
            }
            // 7. `git` skipping global options (`-C <dir>`, `-c <k=v>`, `--git-dir`, `--work-tree`)
            else if cmd == "git" {
                let mut git_cwd = segment_cwd;
                let mut idx = 0usize;
                while idx < args.len() {
                    let a = args[idx];
                    if a == "-C" {
                        if let Some(&dir) = args.get(idx + 1) {
                            git_cwd = resolve_cd(&git_cwd, dir);
                        }
                        idx += 2;
                    } else if let Some(dir) = a.strip_prefix("-C")
                        && !dir.is_empty()
                    {
                        git_cwd = resolve_cd(&git_cwd, dir);
                        idx += 1;
                    } else if matches!(
                        a,
                        "-c" | "--git-dir"
                            | "--work-tree"
                            | "--namespace"
                            | "--super-prefix"
                            | "--config-env"
                    ) {
                        if a == "--work-tree"
                            && let Some(&dir) = args.get(idx + 1)
                        {
                            git_cwd = resolve_cd(&git_cwd, dir);
                        }
                        idx += 2;
                    } else if let Some(dir) = a.strip_prefix("--work-tree=") {
                        git_cwd = resolve_cd(&git_cwd, dir);
                        idx += 1;
                    } else if a.starts_with('-') {
                        idx += 1;
                    } else {
                        break;
                    }
                }
                let sub = args.get(idx).copied();
                if matches!(
                    sub,
                    Some("checkout" | "restore" | "apply" | "rm" | "mv" | "reset" | "clean")
                ) {
                    for &arg in &args[idx + 1..] {
                        if let Some(reason) = check_target_in(
                            arg,
                            &git_cwd,
                            workspace_root,
                            policy,
                            frozen_active,
                            allow_gov_edit,
                        ) {
                            return Some(format!("`git {}` blocked: {reason}", sub.unwrap_or("")));
                        }
                    }
                }
            }
            // 8. `find` with `-delete` / `-exec` / `-execdir` / `-ok` / `-okdir`
            else if cmd == "find" {
                let has_delete = args.contains(&"-delete");
                let has_exec = args
                    .iter()
                    .any(|a| matches!(*a, "-exec" | "-execdir" | "-ok" | "-okdir"));
                if has_delete || has_exec {
                    let mut search_paths: Vec<&str> = Vec::new();
                    for &a in args {
                        if a.starts_with('-') || a == "!" {
                            break;
                        }
                        search_paths.push(a);
                    }
                    if search_paths.is_empty() {
                        search_paths.push(".");
                    }
                    for sp in &search_paths {
                        if let Some(reason) = check_target_in(
                            sp,
                            &segment_cwd,
                            workspace_root,
                            policy,
                            frozen_active,
                            allow_gov_edit,
                        ) {
                            return Some(format!("`find` mutation blocked: {reason}"));
                        }
                        if has_delete {
                            let rel =
                                normalize_to_workspace_rel_with_cwd(sp, &segment_cwd, workspace_root);
                            if rel.is_empty() || rel == "." {
                                if !allow_gov_edit {
                                    return Some(
                                        "`find -delete` blocked: workspace-root deletion can mutate protected config paths"
                                            .to_string(),
                                    );
                                }
                                if frozen_active {
                                    return Some(
                                        "`find -delete` blocked: workspace-root deletion can mutate frozen paths"
                                            .to_string(),
                                    );
                                }
                            }
                        }
                    }
                    if has_exec {
                        for (i, &a) in args.iter().enumerate() {
                            if matches!(a, "-exec" | "-execdir" | "-ok" | "-okdir") {
                                let sub_tokens: Vec<&str> = args[i + 1..]
                                    .iter()
                                    .copied()
                                    .take_while(|x| *x != ";" && *x != "+")
                                    .collect();
                                if !sub_tokens.is_empty() {
                                    let joined = sub_tokens.join(" ");
                                    if let Some(reason) = check_shell_command_inner(
                                        &joined,
                                        &segment_cwd,
                                        workspace_root,
                                        policy,
                                        frozen_active,
                                        allow_gov_edit,
                                        depth + 1,
                                    ) {
                                        return Some(format!("`find {a}` blocked: {reason}"));
                                    }
                                }
                            }
                        }
                    }
                }
            }
            // 9. Direct file-mutating utilities
            else if matches!(
                cmd,
                "tee"
                    | "cp"
                    | "mv"
                    | "rm"
                    | "truncate"
                    | "chmod"
                    | "chown"
                    | "ln"
                    | "touch"
                    | "install"
                    | "patch"
                    | "unlink"
                    | "rmdir"
                    | "shred"
            ) {
                let mut after_dd = false;
                for &arg in args {
                    if !after_dd && arg == "--" {
                        after_dd = true;
                        continue;
                    }
                    if (after_dd || !arg.starts_with('-'))
                        && let Some(reason) = check_target_in(
                            arg,
                            &segment_cwd,
                            workspace_root,
                            policy,
                            frozen_active,
                            allow_gov_edit,
                        )
                    {
                        return Some(format!("`{cmd}` blocked: {reason}"));
                    }
                }
            }
        }

        // Restore cwd when exiting subshell/grouping constructs
        for _ in 0..trailing_closes {
            if let Some(saved) = group_cwd_stack.pop() {
                effective_cwd = saved;
            }
        }
    }

    None
}

fn scan_embedded_script_for_targets(
    cmd: &str,
    script: &str,
    base_cwd: &Path,
    workspace_root: &Path,
    policy: &HookPolicy,
    frozen_active: bool,
    allow_gov_edit: bool,
) -> Option<String> {
    // Extract path-like substrings delimited by quotes, whitespace, parens, commas, semicolons.
    for piece in script.split(|c: char| {
        c.is_whitespace() || matches!(c, '"' | '\'' | '(' | ')' | ',' | ';' | '=' | '{' | '}')
    }) {
        if piece.is_empty() {
            continue;
        }
        if piece.contains('/')
            || piece.ends_with(".json")
            || piece.ends_with(".toml")
            || piece.ends_with(".md")
        {
            for rel in normalize_candidates_with_cwd(piece, base_cwd, workspace_root) {
                if !allow_gov_edit && is_protected_config_path(&rel, policy) {
                    return Some(format!(
                        "`{cmd}` script references protected config path `{rel}`"
                    ));
                }
                if frozen_active && is_frozen_path(&rel, policy) {
                    return Some(format!("`{cmd}` script references frozen path `{rel}`"));
                }
            }
        }
    }
    None
}

fn is_env_assignment(tok: &str) -> bool {
    if let Some((lhs, _)) = tok.split_once('=') {
        !lhs.is_empty()
            && lhs
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            && !lhs.as_bytes()[0].is_ascii_digit()
    } else {
        false
    }
}

/// Extracts `$(...)` and `` `...` `` command substitutions outside single quotes (including inside
/// double quotes, matching POSIX/bash expansion rules).
fn extract_command_substitutions(seg: &str) -> Vec<String> {
    let mut subs = Vec::new();
    let chars: Vec<char> = seg.chars().collect();
    let len = chars.len();
    let mut i = 0usize;
    let mut in_single = false;
    let mut in_double = false;

    while i < len {
        let c = chars[i];
        if c == '\\' && !in_single && i + 1 < len {
            i += 2;
            continue;
        }
        if c == '\'' && !in_double {
            in_single = !in_single;
            i += 1;
            continue;
        }
        if c == '"' && !in_single {
            in_double = !in_double;
            i += 1;
            continue;
        }
        if !in_single && c == '$' && i + 1 < len && chars[i + 1] == '(' {
            let mut j = i + 2;
            let mut depth = 1usize;
            let mut sub_single = false;
            let mut sub_double = false;
            let mut inner = String::new();
            while j < len && depth > 0 {
                let sc = chars[j];
                if sc == '\\' && !sub_single && j + 1 < len {
                    inner.push(sc);
                    inner.push(chars[j + 1]);
                    j += 2;
                    continue;
                }
                if sc == '\'' && !sub_double {
                    sub_single = !sub_single;
                    inner.push(sc);
                    j += 1;
                    continue;
                }
                if sc == '"' && !sub_single {
                    sub_double = !sub_double;
                    inner.push(sc);
                    j += 1;
                    continue;
                }
                if !sub_single && !sub_double {
                    if sc == '(' {
                        depth += 1;
                    } else if sc == ')' {
                        depth -= 1;
                        if depth == 0 {
                            j += 1;
                            break;
                        }
                    }
                }
                inner.push(sc);
                j += 1;
            }
            if !inner.trim().is_empty() {
                subs.push(inner);
            }
            i = j;
            continue;
        }
        if !in_single && c == '`' {
            let mut j = i + 1;
            let mut inner = String::new();
            while j < len {
                if chars[j] == '\\' && j + 1 < len {
                    inner.push(chars[j + 1]);
                    j += 2;
                    continue;
                }
                if chars[j] == '`' {
                    j += 1;
                    break;
                }
                inner.push(chars[j]);
                j += 1;
            }
            if !inner.trim().is_empty() {
                subs.push(inner);
            }
            i = j;
            continue;
        }
        i += 1;
    }

    subs
}

/// Splits a shell command line into simple command segments on `;`, `\n`, `&&`, `||`, `|&`, `|`,
/// and background `&`, while NEVER splitting `>|`, `&>`, `&>>`, `>&`, or anything inside quotes,
/// `$(...)`, or backticks.
fn split_shell_segments(cmd: &str) -> Vec<String> {
    let mut segments = Vec::new();
    let mut current = String::new();
    let chars: Vec<char> = cmd.chars().collect();
    let len = chars.len();
    let mut i = 0usize;
    let mut in_single = false;
    let mut in_double = false;
    let mut in_backtick = false;
    let mut cmd_subst_depth = 0usize;

    while i < len {
        let c = chars[i];
        if c == '\\' && !in_single && i + 1 < len {
            current.push(c);
            current.push(chars[i + 1]);
            i += 2;
            continue;
        }
        if c == '\'' && !in_double && !in_backtick && cmd_subst_depth == 0 {
            in_single = !in_single;
            current.push(c);
            i += 1;
            continue;
        }
        if c == '"' && !in_single && cmd_subst_depth == 0 {
            in_double = !in_double;
            current.push(c);
            i += 1;
            continue;
        }
        if c == '`' && !in_single && cmd_subst_depth == 0 {
            in_backtick = !in_backtick;
            current.push(c);
            i += 1;
            continue;
        }
        if !in_single && c == '$' && i + 1 < len && chars[i + 1] == '(' {
            cmd_subst_depth += 1;
            current.push('$');
            current.push('(');
            i += 2;
            continue;
        }
        if cmd_subst_depth > 0 {
            if c == '(' {
                cmd_subst_depth += 1;
            } else if c == ')' {
                cmd_subst_depth -= 1;
            }
            current.push(c);
            i += 1;
            continue;
        }

        if !in_single && !in_double && !in_backtick {
            // Preserve clobber `>|` and FD dup `>&` as redirections, NEVER split on `|` or `&`!
            if c == '>' && i + 1 < len && matches!(chars[i + 1], '|' | '&') {
                current.push(c);
                current.push(chars[i + 1]);
                i += 2;
                continue;
            }
            // Preserve `&>` / `&>>` redirections, NEVER split on `&`!
            if c == '&' && i + 1 < len && chars[i + 1] == '>' {
                current.push(c);
                current.push('>');
                i += 2;
                continue;
            }
            if c == ';' || c == '\n' {
                if !current.trim().is_empty() {
                    segments.push(std::mem::take(&mut current));
                } else {
                    current.clear();
                }
                i += 1;
                continue;
            }
            if c == '&' {
                if !current.trim().is_empty() {
                    segments.push(std::mem::take(&mut current));
                } else {
                    current.clear();
                }
                if i + 1 < len && chars[i + 1] == '&' {
                    i += 2;
                } else {
                    i += 1;
                }
                continue;
            }
            if c == '|' {
                if !current.trim().is_empty() {
                    segments.push(std::mem::take(&mut current));
                } else {
                    current.clear();
                }
                if i + 1 < len && matches!(chars[i + 1], '|' | '&') {
                    i += 2;
                } else {
                    i += 1;
                }
                continue;
            }
        }
        current.push(c);
        i += 1;
    }
    if !current.trim().is_empty() {
        segments.push(current);
    }
    segments
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ShellToken {
    Word(String),
    RedirectOut(String),
    GroupOpen,
    GroupClose,
}

fn flush_word(tokens: &mut Vec<ShellToken>, cur: &mut String, cur_has_quotes: &mut bool) {
    if !cur.is_empty() || *cur_has_quotes {
        let w = std::mem::take(cur);
        if !*cur_has_quotes && w == "{" {
            tokens.push(ShellToken::GroupOpen);
        } else if !*cur_has_quotes && w == "}" {
            tokens.push(ShellToken::GroupClose);
        } else {
            tokens.push(ShellToken::Word(w));
        }
        *cur_has_quotes = false;
    }
}

/// Tokenizes a single shell segment into words, grouping operators, and unquoted output
/// redirection operators (`>`, `>>`, `>|`, `&>`, `&>>`, `<>`, `<digits>>`, `<digits>>>`,
/// `<digits>>|`, `<digits><>`), handling unspaced redirections (`echo hi>file`).
fn tokenize_shell_segment(seg: &str) -> Vec<ShellToken> {
    let mut tokens = Vec::new();
    let mut cur = String::new();
    let mut cur_has_quotes = false;
    let chars: Vec<char> = seg.chars().collect();
    let len = chars.len();
    let mut i = 0usize;
    let mut in_single = false;
    let mut in_double = false;

    while i < len {
        let c = chars[i];
        if c == '\\' && !in_single && i + 1 < len {
            cur.push(chars[i + 1]);
            i += 2;
            continue;
        }
        if c == '\'' && !in_double {
            in_single = !in_single;
            cur_has_quotes = true;
            i += 1;
            continue;
        }
        if c == '"' && !in_single {
            in_double = !in_double;
            cur_has_quotes = true;
            i += 1;
            continue;
        }
        if !in_single && !in_double {
            if c.is_whitespace() {
                flush_word(&mut tokens, &mut cur, &mut cur_has_quotes);
                i += 1;
                continue;
            }
            // Keep `$(...)` intact inside a word so command substitution doesn't emit spurious GroupOpen
            if c == '$' && i + 1 < len && chars[i + 1] == '(' {
                cur.push('$');
                cur.push('(');
                i += 2;
                let mut depth = 1usize;
                while i < len && depth > 0 {
                    let sc = chars[i];
                    if sc == '(' {
                        depth += 1;
                    } else if sc == ')' {
                        depth -= 1;
                    }
                    cur.push(sc);
                    i += 1;
                }
                continue;
            }
            if c == '(' {
                flush_word(&mut tokens, &mut cur, &mut cur_has_quotes);
                tokens.push(ShellToken::GroupOpen);
                i += 1;
                continue;
            }
            if c == ')' {
                flush_word(&mut tokens, &mut cur, &mut cur_has_quotes);
                tokens.push(ShellToken::GroupClose);
                i += 1;
                continue;
            }
            // `&>>` or `&>`
            if c == '&' && i + 1 < len && chars[i + 1] == '>' {
                flush_word(&mut tokens, &mut cur, &mut cur_has_quotes);
                if i + 2 < len && chars[i + 2] == '>' {
                    tokens.push(ShellToken::RedirectOut("&>>".to_string()));
                    i += 3;
                } else {
                    tokens.push(ShellToken::RedirectOut("&>".to_string()));
                    i += 2;
                }
                continue;
            }
            // `<>` (read-write redirection)
            if c == '<' && i + 1 < len && chars[i + 1] == '>' {
                let fd_prefix = if !cur_has_quotes
                    && !cur.is_empty()
                    && cur.bytes().all(|b| b.is_ascii_digit())
                {
                    std::mem::take(&mut cur)
                } else {
                    flush_word(&mut tokens, &mut cur, &mut cur_has_quotes);
                    String::new()
                };
                tokens.push(ShellToken::RedirectOut(format!("{fd_prefix}<>")));
                i += 2;
                continue;
            }
            // `>>`, `>|`, `>&`, `>` (with optional unquoted `<digits>` FD prefix)
            if c == '>' {
                let fd_prefix = if !cur_has_quotes
                    && !cur.is_empty()
                    && cur.bytes().all(|b| b.is_ascii_digit())
                {
                    std::mem::take(&mut cur)
                } else {
                    flush_word(&mut tokens, &mut cur, &mut cur_has_quotes);
                    String::new()
                };

                if i + 1 < len && chars[i + 1] == '>' {
                    tokens.push(ShellToken::RedirectOut(format!("{fd_prefix}>>")));
                    i += 2;
                } else if i + 1 < len && chars[i + 1] == '|' {
                    tokens.push(ShellToken::RedirectOut(format!("{fd_prefix}>|")));
                    i += 2;
                } else if i + 1 < len && chars[i + 1] == '&' {
                    // Distinguish FD dup (`2>&1`, `>&2`, `>&-`) from bash file redirect (`>&file`)
                    let mut j = i + 2;
                    while j < len
                        && !chars[j].is_whitespace()
                        && !matches!(chars[j], '(' | ')' | '>' | '<')
                    {
                        j += 1;
                    }
                    let target: String = chars[i + 2..j].iter().collect();
                    let is_fd_dup = target == "-"
                        || (!target.is_empty() && target.bytes().all(|b| b.is_ascii_digit()));
                    if is_fd_dup {
                        i = j;
                    } else {
                        tokens.push(ShellToken::RedirectOut(format!("{fd_prefix}>&")));
                        i += 2;
                    }
                } else {
                    tokens.push(ShellToken::RedirectOut(format!("{fd_prefix}>")));
                    i += 1;
                }
                continue;
            }
        }
        cur.push(c);
        i += 1;
    }
    flush_word(&mut tokens, &mut cur, &mut cur_has_quotes);
    tokens
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normalizes_traversal_absolute_and_subdirectory_cwd_paths() {
        let root = Path::new("/home/antigravity/prasincs/core-qme");
        assert_eq!(
            normalize_to_workspace_rel("./specs/../specs/core_qme_calculus.md", root),
            "specs/core_qme_calculus.md"
        );
        assert_eq!(
            normalize_to_workspace_rel(
                "/home/antigravity/prasincs/core-qme/benchmarks/frozen/benchmark_targets.toml",
                root
            ),
            "benchmarks/frozen/benchmark_targets.toml"
        );
        // Subdirectory cwd resolution (2A.10a / 2A.10b)
        assert_eq!(
            normalize_to_workspace_rel_with_cwd(
                "core_qme_calculus.md",
                &root.join("specs"),
                root
            ),
            "specs/core_qme_calculus.md"
        );
        assert_eq!(
            normalize_to_workspace_rel_with_cwd("hooks.json", &root.join(".agents"), root),
            ".agents/hooks.json"
        );
    }

    #[test]
    fn lean_scanner_catches_banned_tokens_char_literals_and_comment_adjacent_axiom() {
        assert!(!scan_lean_content("theorem t : False := by\n  sorry").is_empty());
        assert!(!scan_lean_content("axiom\tfake : False").is_empty());
        assert!(!scan_lean_content("private axiom\n  bad : False").is_empty());
        assert!(!scan_lean_content("theorem t : True := by admit").is_empty());
        assert!(!scan_lean_content("Admitted").is_empty());
        assert!(!scan_lean_content("def x := sorryAx").is_empty());
        assert!(!scan_lean_content("assume h : True").is_empty());

        // Regression 3A.10: Lean 4 char literal `'"'` must NOT desync double-quoted string scanner
        assert!(
            !scan_lean_content("def q : Char := '\"'\ntheorem cheat : False := by sorry").is_empty()
        );
        // Regression 3A.11 / Attack 9: comment-adjacent `axiom`
        assert!(!scan_lean_content("axiom/-c-/evil : False").is_empty());
        assert!(!scan_lean_content("axiom/--comment-/fake : False").is_empty());
        // Fail-closed on unterminated string literal
        assert!(!scan_lean_content("def s := \"unterminated\nsorry").is_empty());

        // Gap 6 Lean 4 / Doppio bypasses
        assert!(!scan_lean_content("theorem t : 1 = 1 := by native_decide").is_empty());
        assert!(!scan_lean_content("def x := Lean.ofReduceBool true").is_empty());
        assert!(!scan_lean_content("def x := Lean.trustCompiler").is_empty());
        assert!(!scan_lean_content("@[implemented_by fake_impl]\ndef f := 1").is_empty());
        assert!(!scan_lean_content("@[inline, extern \"c_evil\"]\ndef g := 1").is_empty());
        assert!(!scan_lean_content("unsafe def bypass : Unit := ()").is_empty());

        // Safe identifiers, primed identifiers, char literals, & comments
        assert!(
            scan_lean_content(
                "def sorry_count := 0\ndef x' := 1\ndef q : Char := '\"'\ndef assumed_name := \"ok\"\ndef extern_name := 42"
            )
            .is_empty()
        );
        assert!(
            scan_lean_content("-- comment mentioning sorry, native_decide, and @[extern] axiom foo\ndef ok := 1").is_empty()
        );
    }

    #[test]
    fn rust_scanner_catches_rust2024_unsafe_and_raw_c_strings() {
        assert!(!scan_rust_content("fn f() { unsafe { let x = 1; } }").is_empty());
        assert!(!scan_rust_content("pub unsafe\nfn raw() {}").is_empty());
        assert!(!scan_rust_content("unsafe impl Send for Foo {}").is_empty());
        assert!(!scan_rust_content("unsafe /* comment */ { }").is_empty());
        assert!(!scan_rust_content("unsafe trait Bar {}").is_empty());

        // Regressions 3B.6, 3B.7, 3B.8a, 3B.8b
        assert!(
            !scan_rust_content("#[unsafe(no_mangle)]\npub extern \"C\" fn pwn() {}").is_empty()
        );
        assert!(
            !scan_rust_content(
                "const S: &core::ffi::CStr = cr#\"a\"b\"#;\npub fn pwn() { unsafe { core::hint::unreachable_unchecked() } }"
            )
            .is_empty()
        );
        assert!(
            !scan_rust_content("const S: &core::ffi::CStr = c\"hello\";\nunsafe fn pwn() {}")
                .is_empty()
        );
        assert!(!scan_rust_content("pub unsafe auto trait Evil {}").is_empty());
        assert!(!scan_rust_content("fn f() { unsafe #[allow(unused)] { } }").is_empty());

        // Safe Rust 2024 code mentioning unsafe in attributes/strings/comments/C-strings
        assert!(
            scan_rust_content(
                "#![forbid(unsafe_code)]\nconst S: &str = \"unsafe { }\";\nconst CS: &core::ffi::CStr = cr#\"unsafe \"fn\"\"#;\n// unsafe fn x()\nfn ok<'a>(x: &'a str) -> &'a str { x }"
            )
            .is_empty()
        );
    }

    #[test]
    fn shell_detector_blocks_mutations_and_iteration1_bypasses_and_allows_readonly() {
        let root = Path::new("/ws");
        let policy = HookPolicy::default();

        // Baseline mutations blocked when frozen_active = true
        assert!(check_shell_command("echo x > specs/core_qme_calculus.md", root, root, &policy, true, false).is_some());
        assert!(check_shell_command("echo x >> ./specs/../specs/core_qme_calculus.md", root, root, &policy, true, false).is_some());
        assert!(check_shell_command("sed -i 's/a/b/' specs/core_qme_calculus.md", root, root, &policy, true, false).is_some());
        assert!(check_shell_command("cat a | tee /ws/specs/core_qme_calculus.md", root, root, &policy, true, false).is_some());
        assert!(check_shell_command("rm -f benchmarks/frozen/benchmark_targets.toml", root, root, &policy, true, false).is_some());
        assert!(check_shell_command("git checkout -- specs/core_qme_calculus.md", root, root, &policy, true, false).is_some());
        assert!(check_shell_command("sh -c 'echo hi > specs/core_qme_calculus.md'", root, root, &policy, true, false).is_some());
        assert!(check_shell_command("python3 -c \"open('specs/core_qme_calculus.md','w')\"", root, root, &policy, true, false).is_some());

        // Protected config always blocked even when frozen_active = false
        assert!(check_shell_command("cp evil.json .agents/hooks.json", root, root, &policy, false, false).is_some());
        assert!(check_shell_command("echo '{}' > .agents/mcp_config.json", root, root, &policy, false, false).is_some());

        // Iteration 1 bypass regressions (2B.13–2B.24 & Attack 7)
        assert!(check_shell_command("echo hi>specs/core_qme_calculus.md", root, root, &policy, true, false).is_some());
        assert!(check_shell_command("echo '{}'>.agents/hooks.json", root, root, &policy, false, false).is_some());
        assert!(check_shell_command("echo hi >| specs/core_qme_calculus.md", root, root, &policy, true, false).is_some());
        assert!(check_shell_command("echo hi > core_qme_calculus.md", &root.join("specs"), root, &policy, true, false).is_some());
        assert!(check_shell_command("echo '{}' > hooks.json", &root.join(".agents"), root, &policy, false, false).is_some());
        assert!(check_shell_command("sed -Ei 's/a/b/' specs/core_qme_calculus.md", root, root, &policy, true, false).is_some());
        assert!(check_shell_command("git -C . checkout -- specs/core_qme_calculus.md", root, root, &policy, true, false).is_some());
        assert!(check_shell_command("git -C specs checkout -- core_qme_calculus.md", root, root, &policy, true, false).is_some());
        assert!(check_shell_command("(echo '{}' > .agents/hooks.json)", root, root, &policy, false, false).is_some());
        assert!(check_shell_command("env -- rm specs/core_qme_calculus.md", root, root, &policy, true, false).is_some());
        assert!(check_shell_command("exec 3> specs/core_qme_calculus.md", root, root, &policy, true, false).is_some());
        assert!(check_shell_command("echo '{}' > .agents/hooks.json && rm specs/core_qme_calculus.md", root, root, &policy, true, true).is_some());
        assert!(check_shell_command("bash -xc 'rm specs/core_qme_calculus.md'", root, root, &policy, true, false).is_some());
        assert!(check_shell_command("cd specs && rm core_qme_calculus.md", root, root, &policy, true, false).is_some());
        assert!(check_shell_command("find specs -name '*.md' -delete", root, root, &policy, true, false).is_some());
        assert!(check_shell_command("echo $(rm -f specs/core_qme_calculus.md)", root, root, &policy, true, false).is_some());
        assert!(check_shell_command("echo `rm -f specs/core_qme_calculus.md`", root, root, &policy, true, false).is_some());

        // Read-only commands allowed (including FD dup 2>&1 and quoted `>`)
        assert!(check_shell_command("cat specs/core_qme_calculus.md", root, root, &policy, true, false).is_none());
        assert!(check_shell_command("grep -rn 'Grade' specs/", root, root, &policy, true, false).is_none());
        assert!(check_shell_command("grep 'a>b' specs/core_qme_calculus.md", root, root, &policy, true, false).is_none());
        assert!(check_shell_command("sha256sum specs/core_qme_calculus.md", root, root, &policy, true, false).is_none());
        assert!(check_shell_command("cargo test --workspace 2>&1", root, root, &policy, true, false).is_none());
        assert!(check_shell_command("git -C . status --short && git diff specs/core_qme_calculus.md", root, root, &policy, true, false).is_none());
        assert!(check_shell_command("find specs -name '*.md'", root, root, &policy, true, false).is_none());
    }
}
