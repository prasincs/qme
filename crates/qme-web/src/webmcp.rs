//! WebMCP (`navigator.modelContext`) + `window.__qmeWebMcp` browser automation & AI agent bridge.
//!
//! Mirrors `prasincs/akshar/crates/akshar-web/src/webmcp.rs` in 100% Pure Rust / `wasm-bindgen`
//! with `#![forbid(unsafe_code)]` and zero external JavaScript libraries.
//!
//! Installs `window.__qmeWebMcp` (`version: "1.0"`, `listTools()`, `callTool(name, args)`,
//! `navigatorModelContext`, `getDiagnostics()`) and registers live tools with
//! `navigator.modelContext.registerTool(...)` whenever supported by the browser host.

#![forbid(unsafe_code)]

use crate::engine::{analyze_source, run_source};
use crate::examples::{CURATED_EXAMPLES, ExampleKind};
use crate::wasm_runner::load_embedded_manifest;
use serde_json::{Value, json};

#[cfg(target_arch = "wasm32")]
use crate::examples::find_example;
#[cfg(target_arch = "wasm32")]
use crate::{PlaygroundState, app_route, asset_url, wasm_runner};

/// Static metadata describing a WebMCP tool exposed by `qme-web`.
#[derive(Debug, Clone, PartialEq)]
pub struct WebMcpToolDescriptor {
    pub name: &'static str,
    pub description: &'static str,
    pub input_schema: Value,
}

/// Canonical list of all 9 QME browser WebMCP tools and their JSON Schemas.
pub fn webmcp_tool_descriptors() -> Vec<WebMcpToolDescriptor> {
    vec![
        WebMcpToolDescriptor {
            name: "qme_switch_tab",
            description: "Navigate the QME web workbench between the Overview, Semantic Zoom Slider, Playground, and Live Wasm Runner views.",
            input_schema: json!({
                "type": "object",
                "properties": {
                    "tab": {
                        "type": "string",
                        "enum": ["overview", "zoom", "playground", "wasm"],
                        "description": "Target tab: `overview`, `zoom`, `playground`, or `wasm`."
                    }
                },
                "required": ["tab"]
            }),
        },
        WebMcpToolDescriptor {
            name: "qme_set_zoom_layer",
            description: "Move the interactive Verified Semantic Zoom slider on `examples/async_channel_l3.qme` to refinement layer `L0`, `L1`, `L2`, or `L3` (optionally navigating to `/zoom`).",
            input_schema: json!({
                "type": "object",
                "properties": {
                    "layer": {
                        "description": "Target refinement layer: integer `0..=3` or string `\"L0\"`, `\"L1\"`, `\"L2\"`, `\"L3\"`."
                    },
                    "navigate": {
                        "type": "boolean",
                        "description": "When true (default), navigate to the `/zoom` page if not already there."
                    }
                },
                "required": ["layer"]
            }),
        },
        WebMcpToolDescriptor {
            name: "qme_list_examples",
            description: "List all curated must-pass showcase and adversarial must-fail `.qme` programs embedded in the playground.",
            input_schema: json!({
                "type": "object",
                "properties": {}
            }),
        },
        WebMcpToolDescriptor {
            name: "qme_load_example",
            description: "Load a curated `.qme` example into the live playground editor by id and run static verification.",
            input_schema: json!({
                "type": "object",
                "properties": {
                    "id": {
                        "type": "string",
                        "description": "Example identifier from `qme_list_examples()` (e.g. `async_channel_l3`, `33_handler_smt_ex_falso`)."
                    }
                },
                "required": ["id"]
            }),
        },
        WebMcpToolDescriptor {
            name: "qme_set_code",
            description: "Replace the active `.qme` source buffer in the playground editor and re-check it.",
            input_schema: json!({
                "type": "object",
                "properties": {
                    "code": {
                        "type": "string",
                        "description": "Complete `.qme` source code to load into the editor."
                    }
                },
                "required": ["code"]
            }),
        },
        WebMcpToolDescriptor {
            name: "qme_check",
            description: "Run QME static verification (QTT grades, OxCaml modes, CFL effects, secret CT, proof-carrying oxiz SMT, Semantic Zoom) on the active playground buffer.",
            input_schema: json!({
                "type": "object",
                "properties": {}
            }),
        },
        WebMcpToolDescriptor {
            name: "qme_run",
            description: "Evaluate a `.qme` function locally in browser Wasm via QME's fail-closed checker and evaluator.",
            input_schema: json!({
                "type": "object",
                "properties": {
                    "fn_name": {
                        "type": "string",
                        "description": "Optional function name to execute; omits to use the active example's default entry or `main`/`demo_*`."
                    }
                }
            }),
        },
        WebMcpToolDescriptor {
            name: "qme_render_viz",
            description: "Render deterministic Grade-0 (`Obs_0`) Mode Graph, Effect Scope Tree, and Semantic Zoom Lattice SVGs via `qme-viz::wasm_api`.",
            input_schema: json!({
                "type": "object",
                "properties": {}
            }),
        },
        WebMcpToolDescriptor {
            name: "qme_run_wasm_demo",
            description: "Fetch, SHA-256 verify, instantiate, and execute a real `.qme`-compiled `wasm32-unknown-unknown` showcase module in the browser.",
            input_schema: json!({
                "type": "object",
                "properties": {
                    "module": {
                        "type": "string",
                        "enum": [
                            "sieve_of_eratosthenes",
                            "fe25519_mul",
                            "aes256_consttime",
                            "async_channel_l3",
                            "effect_handler_bench",
                            "blood_json_parser"
                        ],
                        "description": "Showcase `.wasm` module identifier."
                    },
                    "arg": {
                        "type": "integer",
                        "description": "Optional integer argument passed to exported `run(arg: i32) -> i32`."
                    }
                },
                "required": ["module"]
            }),
        },
    ]
}

/// Maps a WebMCP tab name (`overview` | `zoom` | `playground` | `wasm`) to its canonical SPA route path.
pub fn resolve_tab_route(tab: &str) -> Result<&'static str, String> {
    match tab.trim().to_ascii_lowercase().as_str() {
        "overview" | "home" | "benchmarks" => Ok("/"),
        "zoom" | "semantic-zoom" | "slider" => Ok("/zoom"),
        "playground" | "editor" => Ok("/playground"),
        "wasm" | "wasm-runner" | "runner" => Ok("/wasm-runner"),
        other => Err(format!(
            "unknown tab `{other}`; expected one of `overview`, `zoom`, `playground`, or `wasm`"
        )),
    }
}

/// Pure JSON payload for `qme_set_zoom_layer({ layer })`.
pub fn build_zoom_layer_json(layer_idx: u8) -> Result<Value, String> {
    let idx = usize::from(layer_idx);
    let spec = crate::pages::zoom::ZOOM_LAYERS
        .get(idx)
        .ok_or_else(|| format!("zoom layer index `{layer_idx}` out of range 0..=3"))?;
    let ex = require_example("async_channel_l3")?;
    let slice =
        crate::pages::zoom::extract_layer_snippet(ex.source, spec.start_marker, spec.end_marker);
    Ok(json!({
        "ok": true,
        "layer_index": spec.index,
        "layer": spec.code,
        "title": spec.full_title,
        "badge": spec.badge_label,
        "loc": spec.loc_label,
        "compression": spec.compression_label,
        "displayed_lines": slice.lines().count(),
        "gluing_invariant": spec.gluing_invariant,
        "witness": spec.witness_term,
    }))
}

/// Pure JSON payload for `qme_list_examples()`.
pub fn build_list_examples_json() -> Value {
    let items: Vec<Value> = CURATED_EXAMPLES
        .iter()
        .map(|ex| {
            json!({
                "id": ex.id,
                "label": ex.label,
                "kind": match ex.kind {
                    ExampleKind::Showcase => "showcase",
                    ExampleKind::Adversarial => "adversarial",
                },
                "path": ex.path,
                "summary": ex.summary,
                "default_entry": ex.default_entry,
                "expected_errors": ex.expected_errors,
            })
        })
        .collect();
    json!({
        "count": items.len(),
        "examples": items,
    })
}

/// Serializes an already-computed [`PlaygroundAnalysis`] for `qme_check()`.
pub fn analysis_to_check_json(a: &crate::engine::PlaygroundAnalysis) -> Value {
    let diags: Vec<Value> = a
        .diagnostics
        .iter()
        .map(|d| {
            json!({
                "code": d.code,
                "message": d.message,
                "line": d.line,
                "col": d.col,
            })
        })
        .collect();
    let badges: Vec<Value> = a
        .zoom_badges
        .iter()
        .map(|z| {
            json!({
                "label": z.label,
                "badge": z.badge,
                "is_chain": z.is_chain,
            })
        })
        .collect();
    json!({
        "ok": a.ok,
        "source_sha256": a.source_sha256,
        "diagnostics": diags,
        "smt_discharged": a.smt_discharged,
        "zoom_badges": badges,
        "function_count": a.function_count,
        "effect_count": a.effect_count,
    })
}

/// Pure JSON payload for `qme_check()` given a title and `.qme` source.
pub fn build_check_json(title: &str, source: &str, collapse_trivial: bool) -> Value {
    let a = analyze_source(title, source, collapse_trivial);
    analysis_to_check_json(&a)
}

/// Pure JSON payload for `qme_run({ fn_name })`.
pub fn build_run_json(
    source: &str,
    fn_name: Option<&str>,
    default_int_arg: Option<i128>,
) -> Result<Value, String> {
    let out = run_source(source, fn_name, default_int_arg)?;
    Ok(json!({
        "ok": true,
        "entry_fn": out.entry_fn,
        "value": out.value,
        "smt_discharged": out.smt_discharged,
    }))
}

/// Serializes an already-computed [`PlaygroundAnalysis`] for `qme_render_viz()`.
pub fn analysis_to_viz_json(a: &crate::engine::PlaygroundAnalysis) -> Value {
    json!({
        "ok": a.ok,
        "source_sha256": a.source_sha256,
        "mode_graph_svg": a.mode_graph_svg,
        "effect_tree_svg": a.effect_tree_svg,
        "zoom_lattice_svg": a.zoom_lattice_svg,
        "resource_critical_count": a.resource_critical_count,
        "collapsed_shared_count": a.collapsed_shared_count,
    })
}

/// Pure JSON payload for `qme_render_viz()`.
pub fn build_render_viz_json(title: &str, source: &str, collapse_trivial: bool) -> Value {
    let a = analyze_source(title, source, collapse_trivial);
    analysis_to_viz_json(&a)
}

/// Looks up a showcase `.wasm` module entry in the embedded manifest by id.
pub fn resolve_wasm_demo_module(module_id: &str) -> Result<crate::wasm_runner::ShowcaseModule, String> {
    let manifest = load_embedded_manifest()?;
    manifest
        .modules
        .into_iter()
        .find(|m| m.id == module_id)
        .ok_or_else(|| {
            format!(
                "unknown showcase wasm module `{module_id}`; expected one of: sieve_of_eratosthenes, fe25519_mul, aes256_consttime, async_channel_l3, effect_handler_bench, blood_json_parser"
            )
        })
}

/// Validates that a curated example `id` exists (strict lookup for WebMCP callers).
pub fn require_example(id: &str) -> Result<&'static crate::examples::CuratedExample, String> {
    CURATED_EXAMPLES
        .iter()
        .find(|ex| ex.id == id)
        .ok_or_else(|| format!("unknown example id `{id}`; call `qme_list_examples()` to inspect valid ids"))
}

// ============================================================================
// Browser Wasm32 Bridge (`window.__qmeWebMcp` + `navigator.modelContext`)
// ============================================================================

#[cfg(target_arch = "wasm32")]
mod browser {
    use super::*;
    use js_sys::{Array, Function, Object, Promise, Reflect};
    use leptos::prelude::*;
    use leptos_router::NavigateOptions;
    use leptos_router::hooks::use_navigate;
    use std::cell::{Cell, RefCell};
    use std::collections::HashMap;
    use std::future::Future;
    use std::rc::Rc;
    use wasm_bindgen::JsCast;
    use wasm_bindgen::JsValue;
    use wasm_bindgen::closure::Closure;
    use wasm_bindgen_futures::future_to_promise;

    type ToolHandler = Rc<dyn Fn(Value) -> Promise>;

    #[derive(Debug, Clone, PartialEq, Eq)]
    enum NativeRegistrationState {
        Unsupported,
        Pending,
        Registered,
        Failed(String),
    }

    impl NativeRegistrationState {
        fn as_str(&self) -> &'static str {
            match self {
                Self::Unsupported => "unsupported",
                Self::Pending => "pending",
                Self::Registered => "registered",
                Self::Failed(_) => "failed",
            }
        }

        fn error(&self) -> Option<&str> {
            match self {
                Self::Failed(msg) => Some(msg.as_str()),
                _ => None,
            }
        }
    }

    struct RegisteredTool {
        owner: u64,
        name: String,
        description: String,
        input_schema: Value,
        handler: ToolHandler,
        native_state: NativeRegistrationState,
        _mc_exec: Option<Closure<dyn Fn(JsValue) -> Promise>>,
    }

    thread_local! {
        static REGISTRY: RefCell<HashMap<String, RegisteredTool>> = RefCell::new(HashMap::new());
        static BRIDGE_INSTALLED: RefCell<bool> = const { RefCell::new(false) };
        static NEXT_OWNER_ID: Cell<u64> = const { Cell::new(1) };
    }

    fn next_owner_id() -> u64 {
        NEXT_OWNER_ID.with(|id| {
            let cur = id.get();
            id.set(cur.wrapping_add(1).max(1));
            cur
        })
    }

    fn parse_args_js(args_js: JsValue) -> Value {
        if args_js.is_undefined() || args_js.is_null() {
            Value::Object(serde_json::Map::new())
        } else if let Some(s) = args_js.as_string() {
            serde_json::from_str(&s).unwrap_or(Value::Null)
        } else {
            js_sys::JSON::stringify(&args_js)
                .ok()
                .and_then(|s| s.as_string())
                .and_then(|s| serde_json::from_str(&s).ok())
                .unwrap_or(Value::Null)
        }
    }

    fn has_navigator_model_context(win: &web_sys::Window) -> bool {
        Reflect::get(&win.navigator(), &"modelContext".into())
            .map(|v| !v.is_undefined() && !v.is_null())
            .unwrap_or(false)
    }

    fn has_document_model_context(win: &web_sys::Window) -> bool {
        win.document()
            .and_then(|doc| Reflect::get(&doc, &"modelContext".into()).ok())
            .map(|v| !v.is_undefined() && !v.is_null())
            .unwrap_or(false)
    }

    /// Resolves the browser's native WebMCP host object, preferring `navigator.modelContext`
    /// and falling back to `document.modelContext` (used by Chrome 159 `--enable-features=WebMCP`).
    fn get_model_context(win: &web_sys::Window) -> Option<(JsValue, &'static str)> {
        if let Ok(mc) = Reflect::get(&win.navigator(), &"modelContext".into())
            && !mc.is_undefined()
            && !mc.is_null()
        {
            return Some((mc, "navigator.modelContext"));
        }
        if let Some(doc) = win.document()
            && let Ok(mc) = Reflect::get(&doc, &"modelContext".into())
            && !mc.is_undefined()
            && !mc.is_null()
        {
            return Some((mc, "document.modelContext"));
        }
        None
    }

    /// Ensure `window.__qmeWebMcp` is installed once on startup.
    pub fn init_bridge() {
        let already = BRIDGE_INSTALLED.with(|b| *b.borrow());
        if already {
            return;
        }
        let Some(win) = web_sys::window() else {
            return;
        };

        let obj = Object::new();
        let _ = Reflect::set(&obj, &"version".into(), &"1.0".into());

        let list_fn = Closure::<dyn Fn() -> Array>::new(|| {
            let arr = Array::new();
            REGISTRY.with(|reg| {
                let mut entries: Vec<_> = reg.borrow().values().map(|t| {
                    (t.name.clone(), t.description.clone(), t.input_schema.clone())
                }).collect();
                entries.sort_by(|a, b| a.0.cmp(&b.0));
                for (name, description, input_schema) in entries {
                    let item = json!({
                        "name": name,
                        "description": description,
                        "inputSchema": input_schema,
                    });
                    if let Ok(js) = js_sys::JSON::parse(&item.to_string()) {
                        arr.push(&js);
                    }
                }
            });
            arr
        });
        let _ = Reflect::set(&obj, &"listTools".into(), list_fn.as_ref());
        list_fn.forget();

        let call_fn = Closure::<dyn Fn(String, JsValue) -> Promise>::new(
            |name: String, args_js: JsValue| {
                let args_val = parse_args_js(args_js);
                let maybe_handler =
                    REGISTRY.with(|reg| reg.borrow().get(&name).map(|t| t.handler.clone()));
                match maybe_handler {
                    Some(handler) => handler(args_val),
                    None => Promise::reject(&JsValue::from_str(&format!(
                        "Unknown Core-QME WebMCP tool: {name}"
                    ))),
                }
            },
        );
        let _ = Reflect::set(&obj, &"callTool".into(), call_fn.as_ref());
        call_fn.forget();

        let has_nav_mc = has_navigator_model_context(&win);
        let has_doc_mc = has_document_model_context(&win);
        let mc_source = get_model_context(&win).map(|(_, src)| src);
        let _ = Reflect::set(
            &obj,
            &"navigatorModelContext".into(),
            &JsValue::from_bool(has_nav_mc),
        );
        let _ = Reflect::set(
            &obj,
            &"documentModelContext".into(),
            &JsValue::from_bool(has_doc_mc),
        );
        let _ = Reflect::set(
            &obj,
            &"modelContextSource".into(),
            &mc_source.map_or(JsValue::NULL, JsValue::from_str),
        );

        let diag_fn = Closure::<dyn Fn() -> JsValue>::new(|| {
            let (has_nav_now, has_doc_now, mc_src_now) = web_sys::window()
                .map(|w| {
                    (
                        has_navigator_model_context(&w),
                        has_document_model_context(&w),
                        get_model_context(&w).map(|(_, src)| src),
                    )
                })
                .unwrap_or((false, false, None));
            let tools: Vec<Value> = REGISTRY.with(|reg| {
                reg.borrow()
                    .values()
                    .map(|t| {
                        json!({
                            "name": t.name,
                            "nativeState": t.native_state.as_str(),
                            "error": t.native_state.error(),
                        })
                    })
                    .collect()
            });
            let registered = tools.iter().filter(|t| t["nativeState"] == "registered").count();
            let failed = tools.iter().filter(|t| t["nativeState"] == "failed").count();
            let payload = json!({
                "navigatorModelContext": has_nav_now,
                "documentModelContext": has_doc_now,
                "modelContextSource": mc_src_now,
                "totalTools": tools.len(),
                "nativeRegisteredCount": registered,
                "nativeFailedCount": failed,
                "tools": tools,
            });
            js_sys::JSON::parse(&payload.to_string()).unwrap_or(JsValue::NULL)
        });
        let _ = Reflect::set(&obj, &"getDiagnostics".into(), diag_fn.as_ref());
        diag_fn.forget();

        let _ = Reflect::set(&win, &"__qmeWebMcp".into(), &obj);
        BRIDGE_INSTALLED.with(|b| *b.borrow_mut() = true);
    }

    fn register_raw_tool(
        name: &str,
        description: &str,
        input_schema: Value,
        async_handler: ToolHandler,
    ) -> u64 {
        init_bridge();
        let owner = next_owner_id();

        if let Some(win) = web_sys::window()
            && let Some((mc, _)) = get_model_context(&win)
            && let Ok(unreg_fn) = Reflect::get(&mc, &"unregisterTool".into())
            && let Ok(func) = unreg_fn.dyn_into::<Function>()
            && REGISTRY.with(|reg| reg.borrow().contains_key(name))
        {
            let _ = func.call1(&mc, &JsValue::from_str(name));
        }

        let mut mc_exec = None;
        let mut native_state = NativeRegistrationState::Unsupported;
        let mut pending_promise: Option<Promise> = None;
        if let Some(win) = web_sys::window()
            && let Some((mc, mc_src)) = get_model_context(&win)
            && let Ok(reg_fn) = Reflect::get(&mc, &"registerTool".into())
        {
            match reg_fn.dyn_into::<Function>() {
                Ok(func) => {
                    let tool_obj = Object::new();
                    let _ = Reflect::set(&tool_obj, &"name".into(), &JsValue::from_str(name));
                    let _ = Reflect::set(
                        &tool_obj,
                        &"description".into(),
                        &JsValue::from_str(description),
                    );
                    if let Ok(schema_js) = js_sys::JSON::parse(&input_schema.to_string()) {
                        let _ = Reflect::set(&tool_obj, &"inputSchema".into(), &schema_js);
                    }
                    let h_clone = async_handler.clone();
                    let exec =
                        Closure::<dyn Fn(JsValue) -> Promise>::new(move |args_js: JsValue| {
                            h_clone(parse_args_js(args_js))
                        });
                    let _ = Reflect::set(&tool_obj, &"execute".into(), exec.as_ref());
                    match func.call1(&mc, &tool_obj) {
                        Ok(ret) => {
                            mc_exec = Some(exec);
                            if ret.is_instance_of::<Promise>()
                                && let Ok(promise) = ret.dyn_into::<Promise>()
                            {
                                native_state = NativeRegistrationState::Pending;
                                pending_promise = Some(promise);
                            } else {
                                native_state = NativeRegistrationState::Registered;
                            }
                        }
                        Err(err) => {
                            let msg = err.as_string().unwrap_or_else(|| format!("{err:?}"));
                            native_state = NativeRegistrationState::Failed(msg);
                        }
                    }
                }
                Err(_) => {
                    native_state = NativeRegistrationState::Failed(format!(
                        "{mc_src}.registerTool is not callable"
                    ));
                }
            }
        }

        REGISTRY.with(|reg| {
            reg.borrow_mut().insert(
                name.to_string(),
                RegisteredTool {
                    owner,
                    name: name.to_string(),
                    description: description.to_string(),
                    input_schema,
                    handler: async_handler,
                    native_state,
                    _mc_exec: mc_exec,
                },
            );
        });

        if let Some(promise) = pending_promise {
            let name_owned = name.to_string();
            wasm_bindgen_futures::spawn_local(async move {
                let outcome = wasm_bindgen_futures::JsFuture::from(promise).await;
                REGISTRY.with(|reg| {
                    let mut map = reg.borrow_mut();
                    if let Some(tool) = map.get_mut(&name_owned)
                        && tool.owner == owner
                    {
                        tool.native_state = match outcome {
                            Ok(_) => NativeRegistrationState::Registered,
                            Err(err) => {
                                let msg = err.as_string().unwrap_or_else(|| {
                                    Reflect::get(&err, &"message".into())
                                        .ok()
                                        .and_then(|v| v.as_string())
                                        .unwrap_or_else(|| format!("{err:?}"))
                                });
                                NativeRegistrationState::Failed(msg)
                            }
                        };
                    }
                });
            });
        }

        owner
    }

    pub fn register_sync_tool_owned<F>(
        name: &str,
        description: &str,
        input_schema: Value,
        handler: F,
    ) -> u64
    where
        F: Fn(Value) -> Result<Value, String> + 'static,
    {
        let handler_rc = Rc::new(handler);
        let async_handler: ToolHandler = Rc::new(move |args: Value| {
            let h = handler_rc.clone();
            future_to_promise(async move {
                match h(args) {
                    Ok(val) => js_sys::JSON::parse(&val.to_string())
                        .map_err(|e| JsValue::from_str(&format!("{e:?}"))),
                    Err(msg) => Err(JsValue::from_str(&msg)),
                }
            })
        });
        register_raw_tool(name, description, input_schema, async_handler)
    }

    pub fn register_async_tool_owned<F, Fut>(
        name: &str,
        description: &str,
        input_schema: Value,
        handler: F,
    ) -> u64
    where
        F: Fn(Value) -> Fut + 'static,
        Fut: Future<Output = Result<Value, String>> + 'static,
    {
        let handler_rc = Rc::new(handler);
        let async_handler: ToolHandler = Rc::new(move |args: Value| {
            let fut = handler_rc(args);
            future_to_promise(async move {
                match fut.await {
                    Ok(val) => js_sys::JSON::parse(&val.to_string())
                        .map_err(|e| JsValue::from_str(&format!("{e:?}"))),
                    Err(msg) => Err(JsValue::from_str(&msg)),
                }
            })
        });
        register_raw_tool(name, description, input_schema, async_handler)
    }

    pub fn unregister_tool_owned(name: &str, owner: u64) {
        let removed = REGISTRY.with(|reg| {
            let mut map = reg.borrow_mut();
            if map.get(name).is_some_and(|t| t.owner == owner) {
                map.remove(name).is_some()
            } else {
                false
            }
        });
        if !removed {
            return;
        }
        if let Some(win) = web_sys::window()
            && let Some((mc, _)) = get_model_context(&win)
            && let Ok(unreg_fn) = Reflect::get(&mc, &"unregisterTool".into())
            && let Ok(func) = unreg_fn.dyn_into::<Function>()
        {
            let _ = func.call1(&mc, &JsValue::from_str(name));
        }
    }

    /// Registers all 9 QME WebMCP tools bound to the live Leptos router & `PlaygroundState`.
    pub fn mount_app_tools(state: PlaygroundState) {
        init_bridge();
        let navigate = use_navigate();
        let descriptors = webmcp_tool_descriptors();
        let desc_of = |name: &str| {
            descriptors
                .iter()
                .find(|d| d.name == name)
                .cloned()
                .expect("registered descriptor")
        };

        let mut owned: Vec<(&'static str, u64)> = Vec::with_capacity(9);

        // 1. qme_switch_tab({ tab })
        {
            let d = desc_of("qme_switch_tab");
            let nav = navigate.clone();
            let id = register_sync_tool_owned(d.name, d.description, d.input_schema, move |args| {
                let tab = args
                    .get("tab")
                    .and_then(Value::as_str)
                    .ok_or_else(|| "missing required string field `tab`".to_string())?;
                let route_rel = resolve_tab_route(tab)?;
                let target = app_route(route_rel);
                nav(
                    &target,
                    NavigateOptions {
                        resolve: false,
                        ..Default::default()
                    },
                );
                Ok(json!({ "ok": true, "tab": tab, "route": target }))
            });
            owned.push(("qme_switch_tab", id));
        }

        // 2. qme_set_zoom_layer({ layer, navigate? })
        {
            let d = desc_of("qme_set_zoom_layer");
            let nav = navigate.clone();
            let id = register_sync_tool_owned(d.name, d.description, d.input_schema, move |args| {
                let layer_val = args
                    .get("layer")
                    .ok_or_else(|| "missing required field `layer` (`0..=3` or `\"L0\"`..`\"L3\"`)".to_string())?;
                let layer_idx = if let Some(n) = layer_val.as_u64() {
                    if n <= 3 {
                        n as u8
                    } else {
                        return Err(format!("invalid zoom layer `{n}`; expected `0..=3` or `L0`..`L3`"));
                    }
                } else if let Some(s) = layer_val.as_str() {
                    crate::pages::zoom::parse_zoom_layer(s)?
                } else {
                    return Err("field `layer` must be an integer `0..=3` or string `\"L0\"`..`\"L3\"`".to_string());
                };
                state.zoom_layer.set(layer_idx);
                let should_nav = args
                    .get("navigate")
                    .and_then(Value::as_bool)
                    .unwrap_or(true);
                if should_nav {
                    let target = app_route("/zoom");
                    nav(
                        &target,
                        NavigateOptions {
                            resolve: false,
                            ..Default::default()
                        },
                    );
                }
                build_zoom_layer_json(layer_idx)
            });
            owned.push(("qme_set_zoom_layer", id));
        }

        // 3. qme_list_examples()
        {
            let d = desc_of("qme_list_examples");
            let id = register_sync_tool_owned(d.name, d.description, d.input_schema, |_| {
                Ok(build_list_examples_json())
            });
            owned.push(("qme_list_examples", id));
        }

        // 4. qme_load_example({ id })
        {
            let d = desc_of("qme_load_example");
            let id = register_sync_tool_owned(d.name, d.description, d.input_schema, move |args| {
                let ex_id = args
                    .get("id")
                    .and_then(Value::as_str)
                    .ok_or_else(|| "missing required string field `id`".to_string())?;
                let ex = require_example(ex_id)?;
                state.load_example(ex);
                let a = state.analysis.get_untracked();
                Ok(json!({
                    "id": ex.id,
                    "path": ex.path,
                    "ok": a.ok,
                    "diagnostics_count": a.diagnostics.len(),
                    "smt_discharged": a.smt_discharged,
                }))
            });
            owned.push(("qme_load_example", id));
        }

        // 5. qme_set_code({ code })
        {
            let d = desc_of("qme_set_code");
            let id = register_sync_tool_owned(d.name, d.description, d.input_schema, move |args| {
                let code = args
                    .get("code")
                    .and_then(Value::as_str)
                    .ok_or_else(|| "missing required string field `code`".to_string())?;
                state.set_source_and_check(code.to_string());
                let a = state.analysis.get_untracked();
                Ok(json!({
                    "ok": a.ok,
                    "lines": code.lines().count(),
                    "source_sha256": a.source_sha256,
                    "diagnostics_count": a.diagnostics.len(),
                }))
            });
            owned.push(("qme_set_code", id));
        }

        // 6. qme_check()
        {
            let d = desc_of("qme_check");
            let id = register_sync_tool_owned(d.name, d.description, d.input_schema, move |_| {
                let ex = find_example(&state.selected_id.get_untracked());
                let src = state.source.get_untracked();
                let collapse = state.collapse_trivial.get_untracked();
                let a = analyze_source(ex.path, &src, collapse);
                let out = analysis_to_check_json(&a);
                state.analysis.set(a);
                Ok(out)
            });
            owned.push(("qme_check", id));
        }

        // 7. qme_run({ fn_name })
        {
            let d = desc_of("qme_run");
            let id = register_sync_tool_owned(d.name, d.description, d.input_schema, move |args| {
                let ex = find_example(&state.selected_id.get_untracked());
                let src = state.source.get_untracked();
                let fn_name = args
                    .get("fn_name")
                    .and_then(Value::as_str)
                    .filter(|s| !s.trim().is_empty())
                    .or(ex.default_entry);
                let res = run_source(&src, fn_name, ex.default_int_arg);
                state.eval_result.set(Some(res.clone()));
                match res {
                    Ok(out) => Ok(json!({
                        "ok": true,
                        "entry_fn": out.entry_fn,
                        "value": out.value,
                        "smt_discharged": out.smt_discharged,
                    })),
                    Err(err) => Ok(json!({
                        "ok": false,
                        "error": err,
                    })),
                }
            });
            owned.push(("qme_run", id));
        }

        // 8. qme_render_viz()
        {
            let d = desc_of("qme_render_viz");
            let id = register_sync_tool_owned(d.name, d.description, d.input_schema, move |_| {
                let ex = find_example(&state.selected_id.get_untracked());
                let src = state.source.get_untracked();
                let collapse = state.collapse_trivial.get_untracked();
                let a = analyze_source(ex.path, &src, collapse);
                let out = analysis_to_viz_json(&a);
                state.analysis.set(a);
                Ok(out)
            });
            owned.push(("qme_render_viz", id));
        }

        // 9. qme_run_wasm_demo({ module, arg })
        {
            let d = desc_of("qme_run_wasm_demo");
            let id =
                register_async_tool_owned(d.name, d.description, d.input_schema, move |args| async move {
                    let module_id = args
                        .get("module")
                        .and_then(Value::as_str)
                        .ok_or_else(|| "missing required string field `module`".to_string())?;
                    let meta = resolve_wasm_demo_module(module_id)?;
                    let arg = args
                        .get("arg")
                        .and_then(Value::as_i64)
                        .map(|n| n as i32)
                        .unwrap_or(meta.default_arg);
                    let url = asset_url(&format!("assets/wasm/{}", meta.wasm_file));
                    let exec =
                        wasm_runner::run_wasm_module_in_browser(&url, arg, &meta.sha256_hex).await?;
                    Ok(json!({
                        "ok": true,
                        "module": meta.id,
                        "wasm_file": meta.wasm_file,
                        "arg": arg,
                        "return_value": exec.return_value,
                        "elapsed_ms": exec.elapsed_ms,
                        "fetched_bytes": exec.fetched_bytes,
                        "raw_bytes": meta.raw_bytes,
                        "gzip_bytes": meta.gzip_bytes,
                        "live_sha256": exec.live_sha256,
                        "sha256_matches_manifest": exec.sha256_matches_manifest,
                        "load_source": exec.load_source,
                    }))
                });
            owned.push(("qme_run_wasm_demo", id));
        }

        on_cleanup(move || {
            for (name, owner) in owned {
                unregister_tool_owned(name, owner);
            }
        });
    }
}

/// Initializes `window.__qmeWebMcp` once on browser startup (no-op on native host).
pub fn init_bridge() {
    #[cfg(target_arch = "wasm32")]
    browser::init_bridge();
}

/// Mounts all 9 QME WebMCP tools onto `window.__qmeWebMcp` and `navigator.modelContext`.
#[cfg(target_arch = "wasm32")]
pub fn mount_app_tools(state: PlaygroundState) {
    browser::mount_app_tools(state);
}

#[cfg(not(target_arch = "wasm32"))]
pub fn mount_app_tools(_state: crate::PlaygroundState) {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn webmcp_exposes_all_nine_required_tools() {
        let tools = webmcp_tool_descriptors();
        let names: Vec<&str> = tools.iter().map(|t| t.name).collect();
        assert_eq!(
            names,
            vec![
                "qme_switch_tab",
                "qme_set_zoom_layer",
                "qme_list_examples",
                "qme_load_example",
                "qme_set_code",
                "qme_check",
                "qme_run",
                "qme_render_viz",
                "qme_run_wasm_demo",
            ]
        );
        for t in &tools {
            assert!(!t.description.is_empty());
            assert_eq!(t.input_schema["type"], "object");
        }
    }

    #[test]
    fn webmcp_tab_routing_and_pure_tool_payloads_work() {
        assert_eq!(resolve_tab_route("overview").unwrap(), "/");
        assert_eq!(resolve_tab_route("zoom").unwrap(), "/zoom");
        assert_eq!(resolve_tab_route("playground").unwrap(), "/playground");
        assert_eq!(resolve_tab_route("wasm").unwrap(), "/wasm-runner");
        assert!(resolve_tab_route("invalid").is_err());

        let z0 = build_zoom_layer_json(0).expect("zoom L0");
        assert_eq!(z0["layer"], "L0");
        let z3 = build_zoom_layer_json(3).expect("zoom L3");
        assert_eq!(z3["layer"], "L3");
        assert_eq!(z3["compression"], "29.38× compression");
        assert!(build_zoom_layer_json(4).is_err());

        let list = build_list_examples_json();
        assert_eq!(list["count"].as_u64().unwrap(), CURATED_EXAMPLES.len() as u64);

        let ex = require_example("async_channel_l3").expect("async_channel_l3 exists");
        let chk = build_check_json(ex.path, ex.source, true);
        assert_eq!(chk["ok"], true);
        assert!(chk["smt_discharged"].as_u64().unwrap() >= 13);
        assert!(!chk["zoom_badges"].as_array().unwrap().is_empty());

        let viz = build_render_viz_json(ex.path, ex.source, true);
        assert!(viz["mode_graph_svg"].as_str().unwrap().starts_with("<svg "));
        assert!(viz["zoom_lattice_svg"].as_str().unwrap().starts_with("<svg "));

        let adv = require_example("33_handler_smt_ex_falso").expect("adversarial exists");
        let adv_chk = build_check_json(adv.path, adv.source, true);
        assert_eq!(adv_chk["ok"], false);
        assert!(!adv_chk["diagnostics"].as_array().unwrap().is_empty());

        let run = build_run_json(ex.source, ex.default_entry, ex.default_int_arg).expect("run");
        assert_eq!(run["value"], "(true, true, true)");

        let m = resolve_wasm_demo_module("sieve_of_eratosthenes").expect("sieve manifest");
        assert_eq!(m.wasm_file, "sieve_of_eratosthenes.wasm");
    }
}
