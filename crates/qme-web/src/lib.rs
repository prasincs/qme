//! QME 100% Pure-Rust Leptos 0.8 CSR Web Workbench & Interactive `.qme` Wasm Playground.
//!
//! Built on the exact `prasincs/akshar` Pure-Rust static Wasm stack:
//! - Zero Node.js, zero TypeScript, zero React, zero JS syntax highlighters.
//! - `#![forbid(unsafe_code)]` across the entire crate.
//! - Runs `qme-core` (lexer, parser, mode/linearity/effect/CT checker, evaluator, Grade-0 Rust codegen),
//!   `qme-smt` (proof-carrying `oxiz 0.3.4` kernel), and `qme-viz` (Grade-0 `Obs_0` SVG engine)
//!   100% locally inside the user's browser WebAssembly VM.
//! - Instantiates and runs real `.qme`-compiled `wasm32-unknown-unknown` showcase binaries
//!   with live browser SHA-256 `0 B` Grade-0 erasure verification.
//! - Exposes `window.__qmeWebMcp` + `navigator.modelContext` WebMCP tools (`webmcp`).

#![forbid(unsafe_code)]

pub mod engine;
pub mod examples;
pub mod highlight;
pub mod pages;
pub mod wasm_runner;
pub mod webmcp;

use engine::{EmitRustOutcome, EvalOutcome, PlaygroundAnalysis, analyze_source};
use examples::{CURATED_EXAMPLES, CuratedExample, find_example};
use leptos::prelude::*;
use leptos_router::components::{A, Route, Router, Routes};
use leptos_router::path;
use pages::feedback::FeedbackPage;
use pages::overview::OverviewPage;
use pages::playground::PlaygroundPage;
use pages::runner::WasmRunnerPage;
use pages::zoom::ZoomExplorerPage;
use qme_core::codegen_rust::IntWidth;

/// Shared reactive state for the interactive `.qme` playground and Semantic Zoom slider,
/// accessible to both page views and the `window.__qmeWebMcp` / `navigator.modelContext` bridge.
#[derive(Clone, Copy)]
pub struct PlaygroundState {
    pub selected_id: RwSignal<String>,
    pub source: RwSignal<String>,
    pub int_width_128: RwSignal<bool>,
    pub collapse_trivial: RwSignal<bool>,
    pub analysis: RwSignal<PlaygroundAnalysis>,
    pub eval_result: RwSignal<Option<Result<EvalOutcome, String>>>,
    pub rust_result: RwSignal<Option<Result<EmitRustOutcome, String>>>,
    pub zoom_layer: RwSignal<u8>,
}

impl PlaygroundState {
    pub fn new_default() -> Self {
        let initial = &CURATED_EXAMPLES[0];
        Self {
            selected_id: RwSignal::new(initial.id.to_string()),
            source: RwSignal::new(initial.source.to_string()),
            int_width_128: RwSignal::new(initial.int_width == IntWidth::I128),
            collapse_trivial: RwSignal::new(true),
            analysis: RwSignal::new(analyze_source(initial.path, initial.source, true)),
            eval_result: RwSignal::new(None),
            rust_result: RwSignal::new(None),
            zoom_layer: RwSignal::new(0),
        }
    }

    pub fn load_example(self, ex: &CuratedExample) {
        self.selected_id.set(ex.id.to_string());
        self.source.set(ex.source.to_string());
        self.int_width_128.set(ex.int_width == IntWidth::I128);
        self.eval_result.set(None);
        self.rust_result.set(None);
        let collapse = self.collapse_trivial.get_untracked();
        self.analysis.set(analyze_source(ex.path, ex.source, collapse));
    }

    pub fn set_source_and_check(self, code: String) {
        self.source.set(code.clone());
        self.eval_result.set(None);
        self.rust_result.set(None);
        let ex = find_example(&self.selected_id.get_untracked());
        let collapse = self.collapse_trivial.get_untracked();
        self.analysis.set(analyze_source(ex.path, &code, collapse));
    }

    pub fn recheck(self) {
        let ex = find_example(&self.selected_id.get_untracked());
        let src = self.source.get_untracked();
        let collapse = self.collapse_trivial.get_untracked();
        self.analysis.set(analyze_source(ex.path, &src, collapse));
    }
}

/// Returns the active base path prefix without a trailing slash (e.g. `""` at root `/`
/// or `"/qme"` when `<base href="/qme/" />` is injected by Trunk `--public-url`).
pub fn app_base_path() -> String {
    #[cfg(target_arch = "wasm32")]
    if let Some(win) = web_sys::window()
        && let Some(doc) = win.document()
        && let Ok(Some(base_el)) = doc.query_selector("base[href]")
        && let Some(href) = base_el.get_attribute("href")
        && let Ok(origin) = win.location().origin()
        && let Ok(url) = web_sys::Url::new_with_base(&href, &origin)
    {
        let trimmed = url.pathname().trim_end_matches('/').to_string();
        if !trimmed.is_empty() {
            return trimmed;
        }
    }
    String::new()
}

/// Prefixes an internal SPA route (`"/"`, `"/zoom"`, `"/playground"`, `"/wasm-runner"`) with the active
/// `<base href>` path so navigation works identically at `/` (local) and `/qme/` (GitHub Pages).
pub fn app_route(path: &str) -> String {
    let base = app_base_path();
    let normalized = if path.starts_with('/') {
        path.to_string()
    } else {
        format!("/{path}")
    };
    if base.is_empty() {
        normalized
    } else if normalized == "/" {
        format!("{base}/")
    } else {
        format!("{base}{normalized}")
    }
}

/// Resolves a relative static asset path (e.g. `"assets/wasm/sieve_of_eratosthenes.wasm"`)
/// against the active `<base href>` path.
pub fn asset_url(rel_path: &str) -> String {
    let base = app_base_path();
    let clean = rel_path.trim_start_matches('/');
    if base.is_empty() {
        format!("/{clean}")
    } else {
        format!("{base}/{clean}")
    }
}

/// Renders inline `` `code` `` spans in prose as real `<code class="inline-code">` elements.
#[component]
pub fn InlineCodeText(#[prop(into)] text: String) -> impl IntoView {
    let parts = highlight::split_inline_code(&text);
    parts
        .into_iter()
        .map(|(is_code, seg)| {
            if is_code {
                view! { <code class="inline-code">{seg}</code> }.into_any()
            } else {
                view! { {seg} }.into_any()
            }
        })
        .collect_view()
}

/// Installs the live `window.__qmeWebMcp` + `navigator.modelContext` tools inside `<Router>`.
#[component]
fn WebMcpMount(state: PlaygroundState) -> impl IntoView {
    webmcp::mount_app_tools(state);
    view! { <span style="display:none" data-webmcp="qme-v1"></span> }
}

#[component]
pub fn App() -> impl IntoView {
    let router_base = app_base_path();
    let playground_state = PlaygroundState::new_default();
    provide_context(playground_state);

    view! {
        <Router base=router_base>
            <WebMcpMount state=playground_state />
            <a href="#main-content" class="skip-link">
                "Skip to main content"
            </a>

            <header class="topbar">
                <A href=app_route("/") attr:class="brand" attr:title="QME Verified Systems Workbench">
                    <span class="brand-mark" aria-hidden="true">"QME"</span>
                    <span>"QME"</span>
                </A>

                <nav class="nav-links" aria-label="Primary navigation">
                    <A href=app_route("/") exact=true attr:class="nav-link">
                        "Overview & Benchmarks"
                    </A>
                    <A href=app_route("/zoom") attr:class="nav-link">
                        "Semantic Zoom"
                    </A>
                    <A href=app_route("/playground") attr:class="nav-link">
                        "Playground (.qme)"
                    </A>
                    <A href=app_route("/wasm-runner") attr:class="nav-link">
                        "Live .qme → .wasm"
                    </A>
                    <A href=app_route("/feedback") attr:class="nav-link">
                        "Feedback"
                    </A>
                    <a
                        href="https://github.com/prasincs/qme"
                        target="_blank"
                        rel="noopener noreferrer"
                        class="nav-link"
                        title="View source on GitHub (prasincs/qme)"
                    >
                        <svg width="15" height="15" viewBox="0 0 16 16" fill="currentColor" aria-hidden="true">
                            <path d="M8 0C3.58 0 0 3.58 0 8c0 3.54 2.29 6.53 5.47 7.59.4.07.55-.17.55-.38 0-.19-.01-.82-.01-1.49-2.01.37-2.53-.49-2.69-.94-.09-.23-.48-.94-.82-1.13-.28-.15-.68-.52-.01-.53.63-.01 1.08.58 1.23.82.72 1.21 1.87.87 2.33.66.07-.52.28-.87.51-1.07-1.78-.2-3.64-.89-3.64-3.95 0-.87.31-1.59.82-2.15-.08-.2-.36-1.02.08-2.12 0 0 .67-.21 2.2.82.64-.18 1.32-.27 2-.27s1.36.09 2 .27c1.53-1.04 2.2-.82 2.2-.82.44 1.1.16 1.92.08 2.12.51.56.82 1.27.82 2.15 0 3.07-1.87 3.75-3.65 3.95.29.25.54.73.54 1.48 0 1.07-.01 1.93-.01 2.2 0 .21.15.46.55.38A8.01 8.01 0 0 0 16 8c0-4.42-3.58-8-8-8z"/>
                        </svg>
                        <span>"GitHub"</span>
                    </a>
                </nav>

                <div class="topbar-spacer"></div>

                <span class="topbar-pill" title="Compiler, oxiz SMT kernel, qme-viz, and WebMCP execute locally in WebAssembly">
                    "100% Pure Rust · Local Wasm · WebMCP"
                </span>
            </header>

            <Routes fallback=OverviewPage>
                <Route path=path!("/") view=OverviewPage />
                <Route path=path!("/zoom") view=ZoomExplorerPage />
                <Route path=path!("/playground") view=PlaygroundPage />
                <Route path=path!("/wasm-runner") view=WasmRunnerPage />
                <Route path=path!("/feedback") view=FeedbackPage />
            </Routes>

            <footer class="footer">
                "QME (Apache-2.0) · Mechanized Core-QME Kernel · Pure-Rust Leptos 0.8 CSR + Trunk Wasm Stack · WebMCP ("
                <code class="inline-code">"window.__qmeWebMcp"</code>
                ") · Zero Node.js/TS/React · "
                <a href="https://github.com/prasincs/qme" target="_blank" rel="noopener noreferrer">
                    "github.com/prasincs/qme"
                </a>
            </footer>
        </Router>
    }
}

/// Mounts the QME Leptos CSR SPA onto `document.body` and removes the no-Wasm fallback box.
pub fn mount_app() {
    console_error_panic_hook::set_once();
    webmcp::init_bridge();
    if let Some(el) = web_sys::window()
        .and_then(|w| w.document())
        .and_then(|d| d.get_element_by_id("qme-nowasm-fallback"))
    {
        el.remove();
    }
    leptos::mount::mount_to_body(App);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn route_and_asset_helpers_work_on_native_host() {
        assert_eq!(app_route("/"), "/");
        assert_eq!(app_route("/zoom"), "/zoom");
        assert_eq!(app_route("/playground"), "/playground");
        assert_eq!(app_route("wasm-runner"), "/wasm-runner");
        assert_eq!(app_route("/feedback"), "/feedback");
        assert_eq!(
            asset_url("assets/wasm/sieve_of_eratosthenes.wasm"),
            "/assets/wasm/sieve_of_eratosthenes.wasm"
        );
    }
}
