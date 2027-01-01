//! Pure-Rust Feedback & GitHub Issue Reporter page (`/feedback`).
//!
//! Mirrors `prasincs/akshar`'s `issue_report.rs` pattern: formats a structured Markdown report
//! with explicit privacy toggles, previews it live, copies the full report to clipboard, and
//! opens a pre-filled `https://github.com/prasincs/qme/issues/new` URL (with UTF-8-safe length
//! clamping below `MAX_GITHUB_URL_LEN`).

#![forbid(unsafe_code)]

use crate::PlaygroundState;
use crate::engine::PlaygroundAnalysis;
use crate::examples::find_example;
use leptos::prelude::*;
use std::fmt::Write as _;

pub const GITHUB_ISSUES_NEW_BASE: &str = "https://github.com/prasincs/qme/issues/new";
pub const MAX_GITHUB_URL_LEN: usize = 6500;

/// Feedback categories mapped to `(display_label, github_labels_csv)`.
pub const FEEDBACK_CATEGORIES: &[(&str, &str)] = &[
    ("Soundness / Verification Bug", "bug,soundness"),
    ("Compiler / Codegen / Cranelift", "bug,codegen"),
    ("Semantic Zoom / Honest Labels", "zoom,ux"),
    ("Playground / Wasm / WebMCP", "web,bug"),
    ("Benchmark / Performance", "perf,bench"),
    ("Ergonomics / Syntax / Docs", "enhancement,docs"),
    ("Other Feedback", "feedback"),
];

/// Pure-Rust inputs used to format Markdown reports and pre-filled GitHub issue URLs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FeedbackReportInput {
    pub category_idx: usize,
    pub title: String,
    pub summary: String,
    pub expected: String,
    pub include_diagnostics: bool,
    pub include_source: bool,
    pub example_id: String,
    pub example_path: String,
    pub int_width_128: bool,
    pub check_ok: bool,
    pub diagnostic_codes: Vec<String>,
    pub smt_discharged: usize,
    pub source_sha256: String,
    pub source: String,
    pub user_agent: Option<String>,
}

/// Form fields captured directly from the `/feedback` UI controls.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FeedbackForm {
    pub category_idx: usize,
    pub title: String,
    pub summary: String,
    pub expected: String,
    pub include_diagnostics: bool,
    pub include_source: bool,
}

impl FeedbackReportInput {
    pub fn category_label(&self) -> &'static str {
        FEEDBACK_CATEGORIES
            .get(self.category_idx)
            .unwrap_or(&FEEDBACK_CATEGORIES[0])
            .0
    }

    pub fn github_labels(&self) -> &'static str {
        FEEDBACK_CATEGORIES
            .get(self.category_idx)
            .unwrap_or(&FEEDBACK_CATEGORIES[0])
            .1
    }

    pub fn from_playground(
        form: FeedbackForm,
        example_id: &str,
        int_width_128: bool,
        source: String,
        analysis: &PlaygroundAnalysis,
        user_agent: Option<String>,
    ) -> Self {
        let ex = find_example(example_id);
        let diagnostic_codes = analysis
            .diagnostics
            .iter()
            .map(|d| format!("{} (L{}:C{})", d.code, d.line, d.col))
            .collect();
        Self {
            category_idx: form.category_idx,
            title: form.title,
            summary: form.summary,
            expected: form.expected,
            include_diagnostics: form.include_diagnostics,
            include_source: form.include_source,
            example_id: ex.id.to_string(),
            example_path: ex.path.to_string(),
            int_width_128,
            check_ok: analysis.ok,
            diagnostic_codes,
            smt_discharged: analysis.smt_discharged,
            source_sha256: analysis.source_sha256.clone(),
            source,
            user_agent,
        }
    }
}

/// RFC 3986 percent-encoding for query parameter values.
pub fn percent_encode(input: &str) -> String {
    let mut out = String::with_capacity(input.len() + input.len() / 4);
    for byte in input.bytes() {
        let unreserved = byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'_' | b'.' | b'~');
        if unreserved {
            out.push(byte as char);
        } else {
            let _ = write!(out, "%{byte:02X}");
        }
    }
    out
}

/// Formats the structured GitHub issue title.
pub fn format_issue_title(input: &FeedbackReportInput) -> String {
    let trimmed = input.title.trim();
    if trimmed.is_empty() {
        format!("[{}]: ", input.category_label())
    } else {
        format!("[{}]: {trimmed}", input.category_label())
    }
}

/// Formats the full Markdown body, strictly enforcing `include_diagnostics` and `include_source`.
pub fn format_markdown_report(input: &FeedbackReportInput) -> String {
    let mut md = String::new();
    let _ = writeln!(md, "### Category");
    let _ = writeln!(md, "{}\n", input.category_label());

    let _ = writeln!(md, "### Summary");
    if input.summary.trim().is_empty() {
        let _ = writeln!(md, "_(Describe what happened or what you'd like to share.)_\n");
    } else {
        let _ = writeln!(md, "{}\n", input.summary.trim());
    }

    if !input.expected.trim().is_empty() {
        let _ = writeln!(md, "### Expected Behavior / Suggestion");
        let _ = writeln!(md, "{}\n", input.expected.trim());
    }

    if input.include_diagnostics {
        let _ = writeln!(md, "### Playground Diagnostics");
        let width = if input.int_width_128 { "i128" } else { "i64" };
        let status = if input.check_ok { "pass" } else { "fail" };
        let _ = writeln!(md, "- Active example: `{}` (`{}`)", input.example_id, input.example_path);
        let _ = writeln!(md, "- Int width: `{width}`");
        let _ = writeln!(
            md,
            "- Checker status: `{status}` (`{}` SMT discharges)",
            input.smt_discharged
        );
        if !input.source_sha256.is_empty() {
            let short = &input.source_sha256[..input.source_sha256.len().min(12)];
            let _ = writeln!(md, "- Source SHA-256: `{short}`");
        }
        if !input.diagnostic_codes.is_empty() {
            let _ = writeln!(md, "- Diagnostics: `{}`", input.diagnostic_codes.join(", "));
        }
        if let Some(ua) = input.user_agent.as_deref().map(str::trim).filter(|s| !s.is_empty()) {
            let _ = writeln!(md, "- Browser: `{ua}`");
        }
        md.push('\n');
    }

    if input.include_source && !input.source.trim().is_empty() {
        let _ = writeln!(md, "### Active `.qme` Source");
        let _ = writeln!(md, "```qme");
        let _ = writeln!(md, "{}", input.source.trim_end());
        let _ = writeln!(md, "```\n");
    } else if !input.include_source {
        let _ = writeln!(md, "_(Active `.qme` source omitted by privacy toggle.)_\n");
    }

    md.push_str("---\n_Prepared locally in the QME Wasm Playground._\n");
    md
}

/// Truncates `text` cleanly on a UTF-8 char boundary so `percent_encode(text).len() <= max_encoded`.
fn truncate_for_encoded_len(text: &str, max_encoded: usize) -> (String, bool) {
    let mut used = 0usize;
    let mut end = 0usize;
    let mut truncated = false;
    for (idx, ch) in text.char_indices() {
        let mut buf = [0u8; 4];
        let enc_len: usize = ch
            .encode_utf8(&mut buf)
            .bytes()
            .map(|b| {
                if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'~') {
                    1
                } else {
                    3
                }
            })
            .sum();
        if used + enc_len > max_encoded {
            truncated = true;
            break;
        }
        used += enc_len;
        end = idx + ch.len_utf8();
    }
    (text[..end].to_string(), truncated)
}

/// Builds a pre-filled GitHub issue URL, returning `(url, was_truncated)`.
pub fn build_github_issue_url(input: &FeedbackReportInput) -> (String, bool) {
    let title = format_issue_title(input);
    let labels = input.github_labels();
    let prefix = format!(
        "{GITHUB_ISSUES_NEW_BASE}?labels={}&title={}&body=",
        percent_encode(labels),
        percent_encode(&title),
    );
    let body = format_markdown_report(input);
    let encoded_body = percent_encode(&body);
    if prefix.len() + encoded_body.len() <= MAX_GITHUB_URL_LEN {
        return (format!("{prefix}{encoded_body}"), false);
    }

    let suffix = "\n\n_(Report truncated to fit GitHub URL limit — click \"Copy Markdown Report\" in the playground and paste the full body here.)_";
    let encoded_suffix = percent_encode(suffix);
    let budget = MAX_GITHUB_URL_LEN
        .saturating_sub(prefix.len())
        .saturating_sub(encoded_suffix.len());
    let (short_body, _) = truncate_for_encoded_len(&body, budget);
    (
        format!("{prefix}{}{encoded_suffix}", percent_encode(&short_body)),
        true,
    )
}

#[cfg(target_arch = "wasm32")]
fn browser_user_agent() -> Option<String> {
    web_sys::window().and_then(|w| w.navigator().user_agent().ok())
}

#[cfg(not(target_arch = "wasm32"))]
fn browser_user_agent() -> Option<String> {
    None
}

#[cfg(target_arch = "wasm32")]
fn copy_text_to_clipboard(text: String, status: RwSignal<Option<String>>) {
    use wasm_bindgen::JsCast;
    use wasm_bindgen_futures::spawn_local;

    let Some(win) = web_sys::window() else {
        status.set(Some("Clipboard unavailable in this environment.".to_string()));
        return;
    };
    let nav = win.navigator();
    let Ok(clip_val) = js_sys::Reflect::get(&nav, &"clipboard".into()) else {
        status.set(Some("Clipboard API unavailable; select & copy from preview.".to_string()));
        return;
    };
    let Ok(write_fn) = js_sys::Reflect::get(&clip_val, &"writeText".into()) else {
        status.set(Some("Clipboard API unavailable; select & copy from preview.".to_string()));
        return;
    };
    let Ok(func) = write_fn.dyn_into::<js_sys::Function>() else {
        status.set(Some("Clipboard API unavailable; select & copy from preview.".to_string()));
        return;
    };
    match func.call1(&clip_val, &text.into()) {
        Ok(promise_val) => {
            if let Ok(promise) = promise_val.dyn_into::<js_sys::Promise>() {
                spawn_local(async move {
                    match wasm_bindgen_futures::JsFuture::from(promise).await {
                        Ok(_) => status.set(Some("Copied full Markdown report to clipboard.".to_string())),
                        Err(_) => status.set(Some("Copy blocked by browser; select & copy from preview.".to_string())),
                    }
                });
            } else {
                status.set(Some("Copied full Markdown report to clipboard.".to_string()));
            }
        }
        Err(_) => status.set(Some("Copy blocked by browser; select & copy from preview.".to_string())),
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn copy_text_to_clipboard(_text: String, status: RwSignal<Option<String>>) {
    status.set(Some("Clipboard copy is only available in the browser.".to_string()));
}

#[component]
pub fn FeedbackPage() -> impl IntoView {
    let state = expect_context::<PlaygroundState>();

    let category_idx = RwSignal::new(0usize);
    let title = RwSignal::new(String::new());
    let summary = RwSignal::new(String::new());
    let expected = RwSignal::new(String::new());
    let include_diagnostics = RwSignal::new(true);
    let include_source = RwSignal::new(false);
    let copy_status = RwSignal::new(None::<String>);

    let report_input = Memo::new(move |_| {
        let ex_id = state.selected_id.get();
        let src = state.source.get();
        let analysis = state.analysis.get();
        let form = FeedbackForm {
            category_idx: category_idx.get(),
            title: title.get(),
            summary: summary.get(),
            expected: expected.get(),
            include_diagnostics: include_diagnostics.get(),
            include_source: include_source.get(),
        };
        FeedbackReportInput::from_playground(
            form,
            &ex_id,
            state.int_width_128.get(),
            src,
            &analysis,
            browser_user_agent(),
        )
    });

    let markdown_preview = Memo::new(move |_| format_markdown_report(&report_input.get()));
    let issue_url_and_trunc = Memo::new(move |_| build_github_issue_url(&report_input.get()));

    view! {
        <main id="main-content" class="container-wide">
            <section class="hero" style="padding: 1.55rem 1.75rem; margin-bottom: 1.15rem;">
                <span class="hero-eyebrow">"Feedback & Bug Reports · GitHub Issues"</span>
                <h1 style="font-size: clamp(1.5rem, 2.7vw, 2.15rem); margin: 0.6rem 0 0.4rem;">
                    "Send Feedback or File a Bug on QME"
                </h1>
                <p class="hero-sub" style="margin: 0; font-size: 0.94rem;">
                    "Drafts a structured report right in your browser (matching the "
                    <code class="inline-code">"akshar"</code>
                    " feedback flow), lets you opt in or out of diagnostics and active "
                    <code class="inline-code">".qme"</code>
                    " source, and opens a pre-filled GitHub issue on "
                    <a href="https://github.com/prasincs/qme/issues" target="_blank" rel="noopener noreferrer">
                        "prasincs/qme"
                    </a>
                    "."
                </p>
            </section>

            <div class="zoom-split-grid">
                <section class="card" style="display: flex; flex-direction: column; gap: 0.9rem;">
                    <h2 style="margin: 0; font-size: 1.05rem;">"Issue Details"</h2>

                    <label style="display: flex; flex-direction: column; gap: 0.35rem; font-size: 0.88rem; font-weight: 600;">
                        "Category"
                        <select
                            class="select-input"
                            style="padding: 0.5rem 0.6rem; border-radius: 6px; border: 1px solid var(--border); background: var(--surface); color: var(--ink); font: inherit;"
                            on:change=move |ev| {
                                let v = event_target_value(&ev).parse::<usize>().unwrap_or(0);
                                category_idx.set(v);
                            }
                        >
                            {FEEDBACK_CATEGORIES.iter().enumerate().map(|(i, (label, _))| {
                                view! {
                                    <option value=i.to_string() selected=move || category_idx.get() == i>
                                        {*label}
                                    </option>
                                }
                            }).collect_view()}
                        </select>
                    </label>

                    <label style="display: flex; flex-direction: column; gap: 0.35rem; font-size: 0.88rem; font-weight: 600;">
                        "Short Title"
                        <input
                            type="text"
                            placeholder="e.g., Closure capturing let mut fails in Rust backend"
                            style="padding: 0.5rem 0.65rem; border-radius: 6px; border: 1px solid var(--border); background: var(--surface); color: var(--ink); font: inherit; font-weight: 400;"
                            prop:value=move || title.get()
                            on:input=move |ev| title.set(event_target_value(&ev))
                        />
                    </label>

                    <label style="display: flex; flex-direction: column; gap: 0.35rem; font-size: 0.88rem; font-weight: 600;">
                        "What happened / Feedback"
                        <textarea
                            rows="5"
                            placeholder="Describe the bug, soundness counterexample, benchmark observation, or feature idea..."
                            style="padding: 0.55rem 0.65rem; border-radius: 6px; border: 1px solid var(--border); background: var(--surface); color: var(--ink); font: inherit; font-weight: 400; resize: vertical;"
                            prop:value=move || summary.get()
                            on:input=move |ev| summary.set(event_target_value(&ev))
                        ></textarea>
                    </label>

                    <label style="display: flex; flex-direction: column; gap: 0.35rem; font-size: 0.88rem; font-weight: 600;">
                        "Expected behavior / Suggestion (optional)"
                        <textarea
                            rows="3"
                            placeholder="What should QME have done instead?"
                            style="padding: 0.55rem 0.65rem; border-radius: 6px; border: 1px solid var(--border); background: var(--surface); color: var(--ink); font: inherit; font-weight: 400; resize: vertical;"
                            prop:value=move || expected.get()
                            on:input=move |ev| expected.set(event_target_value(&ev))
                        ></textarea>
                    </label>

                    <div class="card-subtle" style="display: flex; flex-direction: column; gap: 0.55rem;">
                        <div style="font-size: 0.8rem; font-weight: 700; text-transform: uppercase; letter-spacing: 0.05em; color: var(--ink-muted);">
                            "Privacy & Context"
                        </div>
                        <label style="display: flex; gap: 0.5rem; align-items: center; font-size: 0.86rem; cursor: pointer;">
                            <input
                                type="checkbox"
                                prop:checked=move || include_diagnostics.get()
                                on:change=move |ev| include_diagnostics.set(event_target_checked(&ev))
                            />
                            <span>"Include playground diagnostics & browser metadata"</span>
                        </label>
                        <label style="display: flex; gap: 0.5rem; align-items: center; font-size: 0.86rem; cursor: pointer;">
                            <input
                                type="checkbox"
                                prop:checked=move || include_source.get()
                                on:change=move |ev| include_source.set(event_target_checked(&ev))
                            />
                            <span>
                                {move || format!(
                                    "Include active `.qme` source (`{}`, {} chars)",
                                    state.selected_id.get(),
                                    state.source.get().len()
                                )}
                            </span>
                        </label>
                    </div>

                    {move || {
                        let (_, truncated) = issue_url_and_trunc.get();
                        truncated.then(|| view! {
                            <div class="card-subtle" style="border-left: 3px solid #d97706; font-size: 0.84rem;">
                                "Report exceeds GitHub's URL length limit, so the link carries a shortened body. Click "
                                <strong>"Copy Markdown Report"</strong>
                                " and paste the full text into the opened issue."
                            </div>
                        })
                    }}

                    <div class="row" style="gap: 0.65rem; flex-wrap: wrap;">
                        <a
                            class="btn btn-primary"
                            href=move || issue_url_and_trunc.get().0
                            target="_blank"
                            rel="noopener noreferrer"
                        >
                            "Open Pre-Filled GitHub Issue →"
                        </a>
                        <button
                            type="button"
                            class="btn"
                            on:click=move |_| {
                                copy_text_to_clipboard(markdown_preview.get(), copy_status);
                            }
                        >
                            "Copy Markdown Report"
                        </button>
                    </div>

                    {move || copy_status.get().map(|msg| view! {
                        <div style="font-size: 0.84rem; color: var(--ink-muted);">{msg}</div>
                    })}
                </section>

                <section class="card" style="display: flex; flex-direction: column; gap: 0.7rem;">
                    <div class="row" style="justify-content: space-between;">
                        <h2 style="margin: 0; font-size: 1.05rem;">"Live Markdown Preview"</h2>
                        <span class="badge badge-ts">
                            {move || format!("labels: {}", report_input.get().github_labels())}
                        </span>
                    </div>
                    <div class="card-subtle" style="font-size: 0.85rem;">
                        <strong>"Title: "</strong>
                        {move || format_issue_title(&report_input.get())}
                    </div>
                    <pre class="code-block" style="white-space: pre-wrap; word-break: break-word; min-height: 22rem; margin: 0;"><code>{move || markdown_preview.get()}</code></pre>
                </section>
            </div>
        </main>
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_input() -> FeedbackReportInput {
        FeedbackReportInput {
            category_idx: 0,
            title: "assert 1 == 2 passed".to_string(),
            summary: "Handler fact env ordering bug".to_string(),
            expected: "Should fail with E-SMT-Refuted".to_string(),
            include_diagnostics: true,
            include_source: false,
            example_id: "33_handler_smt_ex_falso".to_string(),
            example_path: "examples/adversarial/33_handler_smt_ex_falso.qme".to_string(),
            int_width_128: false,
            check_ok: false,
            diagnostic_codes: vec!["E-SMT-Refuted (L20:C13)".to_string()],
            smt_discharged: 2,
            source_sha256: "abcdef0123456789deadbeef".to_string(),
            source: "fn secret_repro() -> Int { 42 }".to_string(),
            user_agent: Some("Chrome/159".to_string()),
        }
    }

    #[test]
    fn percent_encode_escapes_reserved_and_utf8() {
        assert_eq!(percent_encode("a-b_c.d~e"), "a-b_c.d~e");
        assert_eq!(percent_encode("hi there\n!"), "hi%20there%0A%21");
        assert_eq!(percent_encode("λ"), "%CE%BB");
    }

    #[test]
    fn markdown_report_omits_source_by_default_and_includes_on_opt_in() {
        let mut input = sample_input();
        let md_default = format_markdown_report(&input);
        assert!(md_default.contains("Soundness / Verification Bug"));
        assert!(md_default.contains("E-SMT-Refuted (L20:C13)"));
        assert!(
            !md_default.contains("secret_repro"),
            "Active .qme source must not be included unless opted in"
        );
        assert!(md_default.contains("omitted by privacy toggle"));

        input.include_source = true;
        let md_with_src = format_markdown_report(&input);
        assert!(md_with_src.contains("fn secret_repro() -> Int { 42 }"));

        input.include_diagnostics = false;
        let md_no_diag = format_markdown_report(&input);
        assert!(!md_no_diag.contains("Playground Diagnostics"));
        assert!(!md_no_diag.contains("E-SMT-Refuted (L20:C13)"));
    }

    #[test]
    fn github_issue_url_sets_labels_and_truncates_utf8_safely() {
        let input = sample_input();
        let (url, truncated) = build_github_issue_url(&input);
        assert!(!truncated);
        assert!(url.starts_with(GITHUB_ISSUES_NEW_BASE));
        assert!(url.contains("labels=bug%2Csoundness"));
        assert!(url.len() <= MAX_GITHUB_URL_LEN);

        let mut huge = sample_input();
        huge.include_source = true;
        huge.source = "λ".repeat(4000);
        let (huge_url, huge_truncated) = build_github_issue_url(&huge);
        assert!(huge_truncated);
        assert!(huge_url.len() <= MAX_GITHUB_URL_LEN);
        assert!(huge_url.contains("Copy%20Markdown%20Report"));
    }
}
