#![forbid(unsafe_code)]
//! ADR-032: `wasm32` host interface — multi-function exports, real `extern fn` host imports,
//! and dynamic validation of every value that crosses the boundary.
//!
//! The compiled modules are executed in `wasmi` (a pure-Rust interpreter) against a host that
//! owns the grid, including a hostile host and hostile callers.

use qme_core::codegen_rust::IntWidth;
use qme_harness::playground::{CompileOptions, run_compile_file, wasm_host_crate_source};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use wasmi::{Caller, Engine, Instance, Linker, Module, Store, TypedFunc};

static SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).parent().unwrap().parent().unwrap().to_path_buf()
}

fn life_path() -> PathBuf {
    repo_root().join("examples/wasm_host_life.qme")
}

fn host_opts(exports: &[&str], no_std: bool, out: Option<PathBuf>) -> CompileOptions {
    CompileOptions {
        out_bin: out,
        target_wasm32: true,
        no_std,
        exports: exports.iter().map(ToString::to_string).collect(),
        ..CompileOptions::default()
    }
}

fn build_life(no_std: bool) -> Vec<u8> {
    let out = std::env::temp_dir().join(format!(
        "qme_host_iface_{}_{}.wasm",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let opts = host_opts(&["life_step", "life_neighbours"], no_std, Some(out.clone()));
    assert!(run_compile_file(&life_path(), &opts).expect("build host module"));
    let bytes = std::fs::read(&out).expect("read wasm");
    let _ = std::fs::remove_file(&out);
    bytes
}

/// Host state: the grid, what the host answers for a cell, and a log of writes.
struct Host {
    cells: Vec<i64>,
    writes: usize,
    /// When set, `host_cell` answers this instead of the real cell (a lying host).
    forged_cell: Option<i64>,
}

struct Life {
    store: Store<Host>,
    step: TypedFunc<(i64, i64), i64>,
    neighbours: TypedFunc<(i64, i64, i64, i64), i64>,
}

fn instantiate(wasm: &[u8], cells: Vec<i64>) -> Life {
    let engine = Engine::default();
    let module = Module::new(&engine, wasm).expect("valid wasm");
    let mut linker = <Linker<Host>>::new(&engine);
    linker
        .func_wrap("env", "host_cell", |caller: Caller<'_, Host>, i: i64| -> i64 {
            let host = caller.data();
            host.forged_cell.unwrap_or_else(|| host.cells[usize::try_from(i).expect("index")])
        })
        .expect("link host_cell");
    linker
        .func_wrap("env", "host_set_cell", |mut caller: Caller<'_, Host>, i: i64, alive: i32| {
            let host = caller.data_mut();
            host.cells[usize::try_from(i).expect("index")] = i64::from(alive);
            host.writes += 1;
        })
        .expect("link host_set_cell");
    let mut store = Store::new(&engine, Host { cells, writes: 0, forged_cell: None });
    let instance: Instance =
        linker.instantiate_and_start(&mut store, &module).expect("instantiate");
    let step = instance.get_typed_func(&store, "life_step").expect("export life_step");
    let neighbours =
        instance.get_typed_func(&store, "life_neighbours").expect("export life_neighbours");
    Life { store, step, neighbours }
}

/// Independent reference: one B3/S23 generation on a `w` by `h` torus.
fn reference_step(w: usize, h: usize, cells: &[i64]) -> Vec<i64> {
    let at = |x: usize, y: usize| cells[(y % h) * w + (x % w)];
    let mut next = vec![0; w * h];
    for y in 0..h {
        for x in 0..w {
            let mut n = 0;
            for (dx, dy) in
                [(w - 1, h - 1), (0, h - 1), (1, h - 1), (w - 1, 0), (1, 0), (w - 1, 1), (0, 1), (1, 1)]
            {
                n += at(x + dx, y + dy);
            }
            next[y * w + x] = i64::from(n == 3 || (cells[y * w + x] == 1 && n == 2));
        }
    }
    next
}

/// Deterministic xorshift grid, so runs are reproducible without an RNG dependency.
fn pseudo_random_grid(len: usize, mut seed: u64) -> Vec<i64> {
    (0..len)
        .map(|_| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            i64::from(seed.is_multiple_of(3))
        })
        .collect()
}

#[test]
fn module_exports_named_functions_and_imports_only_the_declared_externs() {
    let wasm = build_life(false);
    let engine = Engine::default();
    let module = Module::new(&engine, &wasm[..]).expect("valid wasm");
    let imports: Vec<(String, String)> =
        module.imports().map(|i| (i.module().to_string(), i.name().to_string())).collect();
    assert_eq!(
        imports,
        [("env".to_string(), "host_cell".to_string()), ("env".to_string(), "host_set_cell".to_string())]
    );
    let exports: Vec<String> = module.exports().map(|e| e.name().to_string()).collect();
    for name in ["life_step", "life_neighbours"] {
        assert!(exports.iter().any(|e| e == name), "missing export `{name}` in {exports:?}");
    }
    // Internal helpers are not part of the host surface.
    assert!(!exports.iter().any(|e| e == "snapshot" || e == "neighbours_in" || e == "qme_entry"));
}

#[test]
fn compiled_step_matches_an_independent_reference_on_std_and_no_std() {
    for no_std in [false, true] {
        let wasm = build_life(no_std);

        // Blinker on 5x5: period 2, population 3.
        let mut blinker = vec![0; 25];
        for i in [11, 12, 13] {
            blinker[i] = 1;
        }
        let mut life = instantiate(&wasm, blinker.clone());
        assert_eq!(life.step.call(&mut life.store, (5, 5)).expect("step"), 3);
        assert_eq!(life.store.data().cells, reference_step(5, 5, &blinker));
        assert_ne!(life.store.data().cells, blinker);
        assert_eq!(life.step.call(&mut life.store, (5, 5)).expect("step"), 3);
        assert_eq!(life.store.data().cells, blinker, "no_std={no_std}: blinker has period 2");
        assert_eq!(life.neighbours.call(&mut life.store, (5, 5, 2, 1)).expect("n"), 3);

        // Differential check over several shapes, including 1-wide tori and the 256 maximum.
        for (case, (w, h)) in [(7, 5), (1, 1), (1, 9), (16, 3), (256, 2)].into_iter().enumerate() {
            let mut expected = pseudo_random_grid(w * h, 0x9E37_79B9_7F4A_7C15 ^ case as u64);
            let mut life = instantiate(&wasm, expected.clone());
            for generation in 0..4 {
                expected = reference_step(w, h, &expected);
                let population =
                    life.step.call(&mut life.store, (w as i64, h as i64)).expect("step");
                assert_eq!(life.store.data().cells, expected, "{w}x{h} generation {generation}");
                assert_eq!(population, expected.iter().sum::<i64>());
            }
        }
    }
}

/// A caller that violates a parameter refinement must trap before any `.qme` code runs:
/// the checker's range proofs assumed `1 <= w <= 256`.
#[test]
fn out_of_contract_arguments_trap_before_any_user_code_runs() {
    let wasm = build_life(false);
    for (w, h) in [(0, 5), (5, 0), (257, 5), (5, 257), (-1, 5), (i64::MIN, 5), (i64::MAX, i64::MAX)] {
        let mut life = instantiate(&wasm, vec![1; 25]);
        let err = life.step.call(&mut life.store, (w, h)).expect_err("must trap");
        assert!(err.to_string().contains("unreachable"), "({w}, {h}): {err}");
        assert_eq!(life.store.data().writes, 0, "({w}, {h}): host state must be untouched");
        assert_eq!(life.store.data().cells, vec![1; 25]);
    }
    // `x`/`y` are plain `Nat`: negative values trap, large ones are reduced by the callee.
    let mut life = instantiate(&wasm, vec![0; 25]);
    assert!(life.neighbours.call(&mut life.store, (5, 5, -1, 0)).is_err());
    assert_eq!(life.neighbours.call(&mut life.store, (5, 5, 1_000_003, 7)).expect("n"), 0);
}

/// A host that lies about an import's declared result type must not be believed.
#[test]
fn a_host_answer_outside_the_declared_result_type_traps() {
    let wasm = build_life(false);
    for forged in [2, -1, 7, i64::MAX] {
        let mut life = instantiate(&wasm, vec![0; 25]);
        life.store.data_mut().forged_cell = Some(forged);
        let err = life.step.call(&mut life.store, (5, 5)).expect_err("must trap");
        assert!(err.to_string().contains("unreachable"), "forged={forged}: {err}");
        assert_eq!(life.store.data().writes, 0, "forged={forged}: nothing may be written");
    }
    // In-contract answers (0 or 1) are accepted.
    let mut life = instantiate(&wasm, vec![0; 25]);
    life.store.data_mut().forged_cell = Some(1);
    assert_eq!(life.step.call(&mut life.store, (5, 5)).expect("step"), 0, "8 neighbours: all die");
}

#[test]
fn user_code_stays_forbid_unsafe_and_glue_holds_the_only_unsafe_tokens() {
    let source = std::fs::read_to_string(life_path()).expect("read example");
    let src = wasm_host_crate_source(&source, &host_opts(&["life_step"], false, None)).expect("crate");
    let (user, glue) = src.split_once("fn __qme_host_trap()").expect("glue marker");
    assert!(user.contains("#[forbid(unsafe_code)]\npub mod __qme_mod {"));
    assert!(!user.contains("unsafe "), "user module must contain no unsafe code");
    assert!(user.contains("super::__qme_host::host_cell("), "extern fn forwards to the import shim");
    assert!(!user.contains("__QME_EXTERN_LOG"), "no test double in a host build");
    assert_eq!(glue.matches("unsafe extern \"C\"").count(), 1);
    assert_eq!(glue.matches("unsafe").count(), 2, "import block + one export attribute");
}

#[test]
fn host_builds_fail_closed_on_signatures_that_cannot_be_validated() {
    let build = |src: &str, exports: &[&str]| wasm_host_crate_source(src, &host_opts(exports, false, None));
    let err = build("fn grid() -> Array<Int, 4> { Array::fill(4, 0) }\n", &["grid"]).unwrap_err();
    assert!(err.contains("cannot cross the host boundary"), "{err}");
    let err = build("extern fn h(a: Array<Int, 4>) -> Int;\nfn f() -> Int { 0 }\n", &["f"]).unwrap_err();
    assert!(err.contains("host"), "{err}");
    let err = build("fn f() -> Int { 0 }\n", &["missing"]).unwrap_err();
    assert!(err.contains("no such function"), "{err}");

    // `--export` needs wasm32 and an output path, and never mixes with test doubles.
    let native = CompileOptions { exports: vec!["life_step".to_string()], ..CompileOptions::default() };
    assert!(run_compile_file(&life_path(), &native).unwrap_err().contains("--target wasm32"));
    let mocked = CompileOptions { mock_externs: true, ..host_opts(&["life_step"], false, None) };
    assert!(run_compile_file(&life_path(), &mocked).unwrap_err().contains("--mock-externs"));
    let _ = IntWidth::I64;
}

#[test]
fn qme_build_export_cli_produces_a_host_module_and_rejects_bad_exports() {
    let qme = env!("CARGO_BIN_EXE_qme");
    let out = std::env::temp_dir().join(format!("qme_host_cli_{}.wasm", std::process::id()));
    let ok = std::process::Command::new(qme)
        .args(["build", "--target", "wasm32", "--export", "life_step,life_neighbours", "-o"])
        .arg(&out)
        .arg(life_path())
        .output()
        .expect("run qme build");
    assert!(ok.status.success(), "{}", String::from_utf8_lossy(&ok.stderr));
    assert!(String::from_utf8_lossy(&ok.stdout).contains("exports=life_step,life_neighbours"));
    let wasm = std::fs::read(&out).expect("wasm written");
    let _ = std::fs::remove_file(&out);
    let mut life = instantiate(&wasm, vec![0; 9]);
    assert_eq!(life.step.call(&mut life.store, (3, 3)).expect("step"), 0);

    // `snapshot` returns an array: not exportable. Without `--export`, an `extern fn`
    // program is still refused rather than compiled against test doubles.
    for args in [
        &["build", "--target", "wasm32", "--export", "snapshot", "-o", "/dev/null"][..],
        &["build", "--target", "wasm32", "-o", "/dev/null"][..],
    ] {
        let bad = std::process::Command::new(qme).args(args).arg(life_path()).output().expect("run");
        assert!(!bad.status.success(), "{args:?} must fail");
    }
}
