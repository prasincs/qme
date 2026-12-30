#![forbid(unsafe_code)]

//! M4 Wave 3 Track A Verification Suite:
//! - Real user-defined algebraic effect handlers (`LinearOneShot`, `AbortiveOneShot`, `Multishot`)
//! - Mutable state capture (disjoint `&mut` & shared `RefCell`)
//! - Real `Multishot` branching via `resume(val)` across all subset-sum targets `{0,3,5,8,4,7}`
//! - Non-primitive abortive handler return values & default fallback parity (zero `panic!`)
//! - Systems ergonomics (`break;`, `continue;`, mutable struct field assignment `s.field = expr;`)
//! - Real `std.io` / `String` / dynamic `Vec` builtins & Blood-class apps (`blood_json_parser.qme`, `blood_bgrep.qme`)
//! - Paired `-O3` ABBA benchmarks vs. hand-written Rust & `0 B` Grade-0 erasure receipts

use qme_core::codegen_rust::{IntWidth, RustCodegenOptions, emit_rust_from_source};
use qme_core::lang::ast::Program;
use qme_core::lang::checker::check_program;
use qme_core::lang::eval::{EvalProgramOutcome, EvalValue, eval_program_fn_with_hooks};
use qme_core::lang::parser::parse_program;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn eval_program_fn(
    program: &Program,
    callee: &str,
    args: Vec<EvalValue>,
    erased: bool,
) -> Result<EvalProgramOutcome, String> {
    eval_program_fn_with_hooks(program, callee, args, BTreeMap::new(), erased)
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn compile_and_run_rust(rust_src: &str, name: &str, opt_level: &str) -> (PathBuf, String) {
    let dir = std::env::temp_dir().join(format!(
        "qme_m4w3_{name}_{}",
        std::process::id()
    ));
    let _ = fs::create_dir_all(&dir);
    let rs_path = dir.join(format!("{name}.rs"));
    let bin_path = dir.join(name);
    fs::write(&rs_path, rust_src).expect("write generated rust source");

    let mut cmd = Command::new("rustc");
    cmd.arg(format!("-Copt-level={opt_level}"))
        .arg("-Ctarget-cpu=native")
        .arg("--edition=2024")
        .arg(&rs_path)
        .arg("-o")
        .arg(&bin_path);
    let output = cmd.output().expect("invoke rustc");
    assert!(
        output.status.success(),
        "rustc failed for {name}:\nSTDOUT:\n{}\nSTDERR:\n{}\nSOURCE:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
        rust_src
    );

    let run = Command::new(&bin_path).output().expect("run compiled binary");
    assert!(
        run.status.success(),
        "compiled binary {name} failed:\nSTDOUT:\n{}\nSTDERR:\n{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr),
    );
    (bin_path, String::from_utf8_lossy(&run.stdout).into_owned())
}

fn text_section_size(bin: &Path) -> Option<u64> {
    let out = Command::new("size").arg("-A").arg(bin).output().ok()?;
    if !out.status.success() {
        return None;
    }
    let s = String::from_utf8_lossy(&out.stdout);
    for line in s.lines() {
        let mut parts = line.split_whitespace();
        if parts.next() == Some(".text") {
            return parts.next().and_then(|n| n.parse::<u64>().ok());
        }
    }
    None
}

fn strip_obs_lines(src: &str) -> String {
    src.lines()
        .filter(|line| !line.trim_start().starts_with("obs {"))
        .collect::<Vec<_>>()
        .join("\n")
}

#[test]
fn user_handlers_demo_eval_erased_and_compiled_o3_parity() {
    let path = repo_root().join("examples/user_handlers_demo.qme");
    let src = fs::read_to_string(&path).expect("read user_handlers_demo.qme");
    let prog = parse_program(&src).expect("parse user_handlers_demo.qme");
    let chk = check_program(&prog);
    assert!(
        chk.diagnostics.is_empty(),
        "user_handlers_demo.qme diagnostics: {:?}",
        chk.diagnostics
    );

    for erased in [false, true] {
        // Handler A vs Handler B on the SAME `Yield` effect produce genuinely different answers!
        let a = eval_program_fn(&prog, "demo_handler_a", vec![EvalValue::Int(5)], erased)
            .expect("eval demo_handler_a");
        assert_eq!(
            a.result,
            Ok(EvalValue::Tuple(vec![
                EvalValue::Int(55),
                EvalValue::Int(5),
                EvalValue::Int(55),
            ]))
        );
        let b = eval_program_fn(&prog, "demo_handler_b", vec![EvalValue::Int(5)], erased)
            .expect("eval demo_handler_b");
        assert_eq!(
            b.result,
            Ok(EvalValue::Tuple(vec![EvalValue::Int(165), EvalValue::Int(5)]))
        );

        // Custom AbortiveOneShot returning non-primitive `Outcome` enum + LIFO defer unwinding!
        let ok_path = eval_program_fn(&prog, "demo_abort_outcome", vec![EvalValue::Int(7)], erased)
            .expect("eval abort ok path");
        assert_eq!(
            ok_path.result,
            Ok(EvalValue::Tuple(vec![EvalValue::Int(14), EvalValue::Int(0)]))
        );
        let ab_path = eval_program_fn(&prog, "demo_abort_outcome", vec![EvalValue::Int(-9)], erased)
            .expect("eval abort fail path");
        assert_eq!(
            ab_path.result,
            Ok(EvalValue::Tuple(vec![EvalValue::Int(-9), EvalValue::Int(21)]))
        );

        // Exhaustive Multishot branch counting + mutable flip counter
        let ms5 = eval_program_fn(&prog, "demo_multishot_count", vec![EvalValue::Int(5)], erased)
            .expect("eval multishot 5");
        assert_eq!(
            ms5.result,
            Ok(EvalValue::Tuple(vec![EvalValue::Int(2), EvalValue::Int(7)]))
        );
        let ms10 = eval_program_fn(&prog, "demo_multishot_count", vec![EvalValue::Int(10)], erased)
            .expect("eval multishot 10");
        assert_eq!(
            ms10.result,
            Ok(EvalValue::Tuple(vec![EvalValue::Int(1), EvalValue::Int(7)]))
        );
        let ms4 = eval_program_fn(&prog, "demo_multishot_count", vec![EvalValue::Int(4)], erased)
            .expect("eval multishot 4");
        assert_eq!(
            ms4.result,
            Ok(EvalValue::Tuple(vec![EvalValue::Int(0), EvalValue::Int(7)]))
        );
    }

    // Compile to native Rust -O3 and verify 100% bit-exact parity
    let emitted = emit_rust_from_source(&src, &RustCodegenOptions::default())
        .expect("emit user_handlers_demo.qme");
    let driver = format!(
        "{}\nfn main() {{\n    assert_eq!(demo_handler_a(5), (55, 5, 55));\n    assert_eq!(demo_handler_b(5), (165, 5));\n    assert_eq!(demo_abort_outcome(7), (14, 0));\n    assert_eq!(demo_abort_outcome(-9), (-9, 21));\n    assert_eq!(demo_multishot_count(5), (2, 7));\n    assert_eq!(demo_multishot_count(10), (1, 7));\n    assert_eq!(demo_multishot_count(4), (0, 7));\n    println!(\"USER_HANDLERS_O3_OK\");\n}}\n",
        emitted.rust_source
    );
    let (_bin, stdout) = compile_and_run_rust(&driver, "user_handlers_demo", "3");
    assert!(stdout.contains("USER_HANDLERS_O3_OK"));
    println!("[M4W3 Receipt] examples/user_handlers_demo.qme: eval == erased == -O3 parity PASS!");
}

#[test]
fn multishot_branch_search_genuine_all_branches_parity() {
    let path = repo_root().join("examples/multishot_branch_search.qme");
    let src = fs::read_to_string(&path).expect("read multishot_branch_search.qme");
    let prog = parse_program(&src).expect("parse multishot_branch_search.qme");
    let chk = check_program(&prog);
    assert!(
        chk.diagnostics.is_empty(),
        "multishot_branch_search.qme diagnostics: {:?}",
        chk.diagnostics
    );

    let cases: &[(i128, bool)] = &[
        (0, true),
        (3, true),
        (5, true),
        (8, true),
        (7, false),
        (4, false),
    ];

    for erased in [false, true] {
        for &(target, expected) in cases {
            let out = eval_program_fn(
                &prog,
                "run_handled_search",
                vec![EvalValue::Int(target)],
                erased,
            )
            .expect("eval run_handled_search");
            assert_eq!(
                out.result,
                Ok(EvalValue::Bool(expected)),
                "multishot eval mismatch for target={target} (erased={erased})"
            );
        }
    }

    let emitted = emit_rust_from_source(&src, &RustCodegenOptions::default())
        .expect("emit multishot_branch_search.qme");
    let driver = format!(
        "{}\nfn main() {{\n    assert_eq!(run_handled_search(0), true);\n    assert_eq!(run_handled_search(3), true);\n    assert_eq!(run_handled_search(5), true);\n    assert_eq!(run_handled_search(8), true);\n    assert_eq!(run_handled_search(7), false);\n    assert_eq!(run_handled_search(4), false);\n    println!(\"MULTISHOT_ALL_BRANCHES_OK\");\n}}\n",
        emitted.rust_source
    );
    let (_bin, stdout) = compile_and_run_rust(&driver, "multishot_all_branches", "3");
    assert!(stdout.contains("MULTISHOT_ALL_BRANCHES_OK"));
    println!("[M4W3 Receipt] examples/multishot_branch_search.qme: REAL branching search verified for targets {{0,3,5,8}}=true and {{4,7}}=false (eval == erased == -O3)!");
}

#[test]
fn shared_capture_and_non_primitive_default_abort_fallback_parity() {
    let src = r#"
effect Tick : LinearOneShot {
  op bump(d: Int) -> Int
}

effect Fail : AbortiveOneShot {
  op abort(code: Int) -> ()
}

struct Pair {
  a: Int,
  b: Int,
}

fn test_shared_capture() -> (Int, Int) {
  let mut count: Int = 10;
  let observed: Int = provide t : Cap<Tick> with {
    op bump(d: Int) -> Int {
      count = count + d;
      return count;
    }
  } in {
    let r1: Int = perform t.bump(5);
    let mid: Int = count;
    let r2: Int = perform t.bump(7);
    r1 + mid + r2
  };
  return (observed, count);
}

fn test_default_struct_abort_fallback() -> (Int, Int, Bool) {
  let p: Pair = provide f : Cap<Fail> {
    let _ = perform f.abort(42);
    Pair { a: 9, b: 9 }
  };
  let flag: Bool = provide f : Cap<Fail> {
    let _ = perform f.abort(7);
    true
  };
  return (p.a, p.b, flag);
}
"#;
    let prog = parse_program(src).expect("parse shared capture & fallback test");
    let chk = check_program(&prog);
    assert!(
        chk.diagnostics.is_empty(),
        "diagnostics: {:?}",
        chk.diagnostics
    );

    let sc = eval_program_fn(&prog, "test_shared_capture", vec![], false).expect("eval shared");
    // r1=15, mid=15, r2=22 => observed=52, final count=22
    assert_eq!(
        sc.result,
        Ok(EvalValue::Tuple(vec![EvalValue::Int(52), EvalValue::Int(22)]))
    );

    let fb = eval_program_fn(&prog, "test_default_struct_abort_fallback", vec![], false)
        .expect("eval fallback");
    assert_eq!(
        fb.result,
        Ok(EvalValue::Tuple(vec![
            EvalValue::Int(0),
            EvalValue::Int(0),
            EvalValue::Bool(false),
        ]))
    );

    let emitted =
        emit_rust_from_source(src, &RustCodegenOptions::default()).expect("emit shared & fallback");
    let driver = format!(
        "{}\nfn main() {{\n    assert_eq!(test_shared_capture(), (52, 22));\n    assert_eq!(test_default_struct_abort_fallback(), (0, 0, false));\n    println!(\"SHARED_AND_FALLBACK_OK\");\n}}\n",
        emitted.rust_source
    );
    let (_bin, stdout) = compile_and_run_rust(&driver, "shared_and_fallback", "3");
    assert!(stdout.contains("SHARED_AND_FALLBACK_OK"));
}

#[test]
fn blood_json_parser_and_bgrep_real_file_io_and_o3_benchmarks() {
    let root = repo_root();
    let json_src =
        fs::read_to_string(root.join("examples/blood_json_parser.qme")).expect("read json qme");
    let bgrep_src =
        fs::read_to_string(root.join("examples/blood_bgrep.qme")).expect("read bgrep qme");

    let json_prog = parse_program(&json_src).expect("parse blood_json_parser.qme");
    let json_chk = check_program(&json_prog);
    assert!(
        json_chk.diagnostics.is_empty(),
        "blood_json_parser.qme diagnostics: {:?}",
        json_chk.diagnostics
    );

    let bgrep_prog = parse_program(&bgrep_src).expect("parse blood_bgrep.qme");
    let bgrep_chk = check_program(&bgrep_prog);
    assert!(
        bgrep_chk.diagnostics.is_empty(),
        "blood_bgrep.qme diagnostics: {:?}",
        bgrep_chk.diagnostics
    );

    // Stage real files on disk to verify genuine `read_file` I/O!
    let tmp_dir = std::env::temp_dir().join(format!("qme_m4w3_io_{}", std::process::id()));
    let _ = fs::create_dir_all(&tmp_dir);
    let valid_json_path = tmp_dir.join("sample.json");
    let invalid_json_path = tmp_dir.join("bad.json");
    let log_path = tmp_dir.join("server.log");

    let sample_json = r#"{"service":"qme-node","port":8080,"features":["qtt","modes","effects","zoom"],"metrics":{"latency_ns":[12,15,11],"ok":true,"err":null,"msg":"hello \"world\""}}"#;
    let bad_json = r#"{"unclosed":[1,2,3}"#;
    let sample_log = "INFO boot ok\nWARN cache miss in worker\nERROR effect timeout in worker\nINFO retry worker ok\nERROR fatal timeout\n";
    fs::write(&valid_json_path, sample_json).expect("write sample.json");
    fs::write(&invalid_json_path, bad_json).expect("write bad.json");
    fs::write(&log_path, sample_log).expect("write server.log");

    let valid_path_s = valid_json_path.to_string_lossy().into_owned();
    let invalid_path_s = invalid_json_path.to_string_lossy().into_owned();
    let log_path_s = log_path.to_string_lossy().into_owned();

    // Verify eval.rs == Grade-0 erased eval.rs on real file I/O
    let eval_json_valid = eval_program_fn(
        &json_prog,
        "parse_json_file",
        vec![EvalValue::Str(valid_path_s.clone())],
        false,
    )
    .expect("eval parse_json_file valid");
    let eval_json_valid_erased = eval_program_fn(
        &json_prog,
        "parse_json_file",
        vec![EvalValue::Str(valid_path_s.clone())],
        true,
    )
    .expect("eval parse_json_file valid erased");
    assert_eq!(eval_json_valid.result, eval_json_valid_erased.result);
    // 2 objects, 2 arrays, 14 strings (9 keys + 5 string values), 4 numbers (8080,12,15,11), valid=true
    assert_eq!(
        eval_json_valid.result,
        Ok(EvalValue::Tuple(vec![
            EvalValue::Int(2),
            EvalValue::Int(2),
            EvalValue::Int(14),
            EvalValue::Int(4),
            EvalValue::Bool(true),
        ]))
    );

    let eval_json_bad = eval_program_fn(
        &json_prog,
        "parse_json_file",
        vec![EvalValue::Str(invalid_path_s.clone())],
        false,
    )
    .expect("eval parse_json_file invalid");
    assert_eq!(
        eval_json_bad.result,
        Ok(EvalValue::Tuple(vec![
            EvalValue::Int(1),
            EvalValue::Int(1),
            EvalValue::Int(1),
            EvalValue::Int(3),
            EvalValue::Bool(false),
        ]))
    );

    let eval_bgrep = eval_program_fn(
        &bgrep_prog,
        "bgrep_file",
        vec![
            EvalValue::Str(log_path_s.clone()),
            EvalValue::Str("worker".to_string()),
        ],
        false,
    )
    .expect("eval bgrep_file");
    let eval_bgrep_erased = eval_program_fn(
        &bgrep_prog,
        "bgrep_file",
        vec![
            EvalValue::Str(log_path_s.clone()),
            EvalValue::Str("worker".to_string()),
        ],
        true,
    )
    .expect("eval bgrep_file erased");
    assert_eq!(eval_bgrep.result, eval_bgrep_erased.result);
    assert_eq!(
        eval_bgrep.result,
        Ok(EvalValue::Tuple(vec![EvalValue::Int(3), EvalValue::Int(3)]))
    );

    // Also verify write_file + str_concat + str_slice + vec_get/vec_set parity!
    let io_roundtrip_src = r#"
fn roundtrip_io_and_vec(path: String) -> (Bool, String, Int) ! IO {
  let msg: String = str_concat("core-", "qme-m4");
  let wrote: Bool = write_file(path, msg);
  let loaded: String = read_file(path);
  let sub: String = str_slice(loaded, 5, 11);
  let mut v: unique Vec<Int> = vec_new();
  v = vec_push(v, 10);
  v = vec_push(v, 20);
  v = vec_set(v, 1, 99);
  let total: Int = vec_get(v, 0) + vec_get(v, 1) + vec_len(v);
  return (wrote && str_eq(loaded, msg), sub, total);
}
"#;
    let rt_path = tmp_dir.join("rt_out.txt").to_string_lossy().into_owned();
    let rt_prog = parse_program(io_roundtrip_src).expect("parse io_roundtrip");
    assert!(check_program(&rt_prog).diagnostics.is_empty());
    let rt_eval = eval_program_fn(
        &rt_prog,
        "roundtrip_io_and_vec",
        vec![EvalValue::Str(rt_path.clone())],
        false,
    )
    .expect("eval roundtrip");
    assert_eq!(
        rt_eval.result,
        Ok(EvalValue::Tuple(vec![
            EvalValue::Bool(true),
            EvalValue::Str("qme-m4".to_string()),
            EvalValue::Int(111),
        ]))
    );
    let rt_emitted = emit_rust_from_source(io_roundtrip_src, &RustCodegenOptions::default()).unwrap();
    let rt_driver = format!(
        "{}\nfn main() {{\n    assert_eq!(roundtrip_io_and_vec({:?}), (true, String::from(\"qme-m4\"), 111));\n    println!(\"IO_VEC_RT_OK\");\n}}\n",
        rt_emitted.rust_source, rt_path
    );
    let (_, rt_out) = compile_and_run_rust(&rt_driver, "io_vec_rt", "3");
    assert!(rt_out.contains("IO_VEC_RT_OK"));

    // Grade-0 0 B erasure check on blood_json_parser.qme and blood_bgrep.qme
    let opts = RustCodegenOptions {
        int_width: IntWidth::I64,
        ..Default::default()
    };
    let json_with_obs = emit_rust_from_source(&json_src, &opts).expect("emit json with obs");
    let json_no_obs =
        emit_rust_from_source(&strip_obs_lines(&json_src), &opts).expect("emit json no obs");
    assert_eq!(json_with_obs.rust_source, json_no_obs.rust_source);
    assert_eq!(json_with_obs.sha256_hex, json_no_obs.sha256_hex);

    let bgrep_with_obs = emit_rust_from_source(&bgrep_src, &opts).expect("emit bgrep with obs");
    let bgrep_no_obs =
        emit_rust_from_source(&strip_obs_lines(&bgrep_src), &opts).expect("emit bgrep no obs");
    assert_eq!(bgrep_with_obs.rust_source, bgrep_no_obs.rust_source);
    assert_eq!(bgrep_with_obs.sha256_hex, bgrep_no_obs.sha256_hex);

    // Paired -O3 ABBA benchmark: blood_json_parser.qme vs hand-written Rust
    let json_bench_driver = format!(
        r#"{qme_code}

fn rust_ref_parse_json(src: &str) -> (i64, i64, i64, i64, bool) {{
    let bytes = src.as_bytes();
    let n = bytes.len();
    let mut pos = 0usize;
    let (mut objs, mut arrs, mut strs, mut nums) = (0i64, 0i64, 0i64, 0i64);
    let mut valid = true;
    let mut stack: Vec<i64> = Vec::new();
    let mut saw = false;
    while pos < n {{
        let b = bytes[pos];
        if matches!(b, b' ' | b'\t' | b'\n' | b'\r') {{ pos += 1; continue; }}
        if b == b'{{' {{ objs += 1; stack.push(1); saw = true; pos += 1; continue; }}
        if b == b'}}' {{
            if stack.pop() != Some(1) {{ valid = false; break; }}
            pos += 1; continue;
        }}
        if b == b'[' {{ arrs += 1; stack.push(2); saw = true; pos += 1; continue; }}
        if b == b']' {{
            if stack.pop() != Some(2) {{ valid = false; break; }}
            pos += 1; continue;
        }}
        if b == b':' || b == b',' {{ pos += 1; continue; }}
        if b == b'"' {{
            strs += 1; saw = true; pos += 1;
            let mut closed = false;
            while pos < n {{
                let ch = bytes[pos];
                if ch == b'\\' {{ pos += 2; continue; }}
                if ch == b'"' {{ pos += 1; closed = true; break; }}
                pos += 1;
            }}
            if !closed {{ valid = false; break; }}
            continue;
        }}
        if b == b'-' || b.is_ascii_digit() {{
            nums += 1; saw = true;
            if b == b'-' {{ pos += 1; }}
            let mut digits = 0i64;
            while pos < n {{
                let ch = bytes[pos];
                if ch.is_ascii_digit() {{ digits += 1; pos += 1; continue; }}
                if matches!(ch, b'.' | b'e' | b'E' | b'+' | b'-') {{ pos += 1; continue; }}
                break;
            }}
            if digits == 0 {{ valid = false; break; }}
            continue;
        }}
        if b == b't' && pos + 4 <= n && &bytes[pos..pos+4] == b"true" {{ saw = true; pos += 4; continue; }}
        if b == b'f' && pos + 5 <= n && &bytes[pos..pos+5] == b"false" {{ saw = true; pos += 5; continue; }}
        if b == b'n' && pos + 4 <= n && &bytes[pos..pos+4] == b"null" {{ saw = true; pos += 4; continue; }}
        valid = false; break;
    }}
    (objs, arrs, strs, nums, valid && saw && stack.is_empty())
}}

fn main() {{
    assert_eq!(parse_json_file({valid_p:?}), (2, 2, 14, 4, true));
    assert_eq!(parse_json_file({bad_p:?}), (1, 1, 1, 3, false));
    assert_eq!(demo_blood_json(), 2324);
    let sample = std::hint::black_box({sample_json:?});
    let iters = 100_000i64;
    let mut q_times = Vec::new();
    let mut r_times = Vec::new();
    for trial in 0..5 {{
        if trial % 2 == 0 {{
            let t0 = std::time::Instant::now();
            let q = std::hint::black_box(bench_json_parse_repeat(sample, iters));
            q_times.push(t0.elapsed().as_nanos() as f64 / 1e6);
            let t1 = std::time::Instant::now();
            let mut r = 0i64;
            for _ in 0..iters {{
                let (o, a, s, nu, ok) = rust_ref_parse_json(sample);
                if ok {{ r += o * 1000 + a * 100 + s * 10 + nu; }}
            }}
            r_times.push(t1.elapsed().as_nanos() as f64 / 1e6);
            assert_eq!(q, std::hint::black_box(r));
        }} else {{
            let t1 = std::time::Instant::now();
            let mut r = 0i64;
            for _ in 0..iters {{
                let (o, a, s, nu, ok) = rust_ref_parse_json(sample);
                if ok {{ r += o * 1000 + a * 100 + s * 10 + nu; }}
            }}
            r_times.push(t1.elapsed().as_nanos() as f64 / 1e6);
            let t0 = std::time::Instant::now();
            let q = std::hint::black_box(bench_json_parse_repeat(sample, iters));
            q_times.push(t0.elapsed().as_nanos() as f64 / 1e6);
            assert_eq!(q, std::hint::black_box(r));
        }}
    }}
    q_times.sort_by(|a, b| a.total_cmp(b));
    r_times.sort_by(|a, b| a.total_cmp(b));
    let q_med = q_times[2];
    let r_med = r_times[2];
    println!("JSON_BENCH qme={{:.3}}ms rust={{:.3}}ms ratio={{:.3}}x", q_med, r_med, q_med / r_med);
}}
"#,
        qme_code = json_with_obs.rust_source,
        valid_p = valid_path_s,
        bad_p = invalid_path_s,
        sample_json = sample_json,
    );
    let (json_bin, json_out) = compile_and_run_rust(&json_bench_driver, "blood_json_bench", "3");
    assert!(json_out.contains("JSON_BENCH"));

    // Paired -O3 ABBA benchmark: blood_bgrep.qme vs hand-written Rust
    let bgrep_bench_driver = format!(
        r#"{qme_code}

fn rust_ref_bgrep(haystack: &str, needle: &str) -> (i64, i64) {{
    let h = haystack.as_bytes();
    let n = needle.as_bytes();
    if h.is_empty() || n.is_empty() {{ return (0, 0); }}
    let first = n[0];
    let mut matching_lines = 0i64;
    let mut total = 0i64;
    let mut start = 0usize;
    while start < h.len() {{
        let mut end = start;
        while end < h.len() && h[end] != b'\n' {{ end += 1; }}
        if end - start >= n.len() {{
            let mut hit = false;
            let limit = end - n.len();
            let mut pos = start;
            while pos <= limit {{
                if h[pos] != first {{ pos += 1; continue; }}
                let mut ok = true;
                for k in 1..n.len() {{
                    if h[pos + k] != n[k] {{ ok = false; break; }}
                }}
                if ok {{
                    total += 1;
                    hit = true;
                    pos += n.len();
                }} else {{
                    pos += 1;
                }}
            }}
            if hit {{ matching_lines += 1; }}
        }}
        start = end + 1;
    }}
    (matching_lines, total)
}}

fn main() {{
    assert_eq!(bgrep_file({log_p:?}, "worker"), (3, 3));
    assert_eq!(demo_blood_bgrep(), (3, 4));
    let hay = std::hint::black_box({log_text:?});
    let pat = std::hint::black_box("worker");
    let iters = 100_000i64;
    let mut q_times = Vec::new();
    let mut r_times = Vec::new();
    for trial in 0..5 {{
        if trial % 2 == 0 {{
            let t0 = std::time::Instant::now();
            let q = std::hint::black_box(bench_bgrep_repeat(hay, pat, iters));
            q_times.push(t0.elapsed().as_nanos() as f64 / 1e6);
            let t1 = std::time::Instant::now();
            let mut r = 0i64;
            for _ in 0..iters {{
                let (l, m) = rust_ref_bgrep(hay, pat);
                r += l * 100 + m;
            }}
            r_times.push(t1.elapsed().as_nanos() as f64 / 1e6);
            assert_eq!(q, std::hint::black_box(r));
        }} else {{
            let t1 = std::time::Instant::now();
            let mut r = 0i64;
            for _ in 0..iters {{
                let (l, m) = rust_ref_bgrep(hay, pat);
                r += l * 100 + m;
            }}
            r_times.push(t1.elapsed().as_nanos() as f64 / 1e6);
            let t0 = std::time::Instant::now();
            let q = std::hint::black_box(bench_bgrep_repeat(hay, pat, iters));
            q_times.push(t0.elapsed().as_nanos() as f64 / 1e6);
            assert_eq!(q, std::hint::black_box(r));
        }}
    }}
    q_times.sort_by(|a, b| a.total_cmp(b));
    r_times.sort_by(|a, b| a.total_cmp(b));
    let q_med = q_times[2];
    let r_med = r_times[2];
    println!("BGREP_BENCH qme={{:.3}}ms rust={{:.3}}ms ratio={{:.3}}x", q_med, r_med, q_med / r_med);
}}
"#,
        qme_code = bgrep_with_obs.rust_source,
        log_p = log_path_s,
        log_text = sample_log,
    );
    let (bgrep_bin, bgrep_out) = compile_and_run_rust(&bgrep_bench_driver, "blood_bgrep_bench", "3");
    assert!(bgrep_out.contains("BGREP_BENCH"));

    println!(
        "[M4W3 Receipt] Blood-Class Apps (-O3, 100k iters, 5x ABBA, 0 B Grade-0 erasure):\n  blood_json_parser.qme (.text={:?} B): {}\n  blood_bgrep.qme       (.text={:?} B): {}",
        text_section_size(&json_bin),
        json_out.trim(),
        text_section_size(&bgrep_bin),
        bgrep_out.trim()
    );
}

#[test]
fn negative_checker_rejections_for_control_flow_field_assign_and_resume() {
    let cases: &[(&str, &str, &str)] = &[
        (
            "break outside loop",
            "fn bad() -> Int { break; return 0; }",
            "E-Control-OutsideLoop",
        ),
        (
            "continue outside loop",
            "fn bad() -> Int { continue; return 0; }",
            "E-Control-OutsideLoop",
        ),
        (
            "break drops linear/once binding declared inside loop",
            r#"
fn bad() -> Int {
  for i in 0..3 {
    let tok: once Int = i;
    break;
  }
  return 0;
}
"#,
            "E-QTT-LinearDrop",
        ),
        (
            "mutable field assignment on immutable aliased struct",
            r#"
struct Point { x: Int, y: Int }
fn bad() -> Int {
  let p: Point = Point { x: 1, y: 2 };
  p.x = 9;
  return p.x;
}
"#,
            "E-Mode-AliasedMutation",
        ),
        (
            "resume inside AbortiveOneShot handler",
            r#"
effect Fail : AbortiveOneShot { op fail(code: Int) -> () }
fn bad() -> Int {
  provide f : Cap<Fail> with {
    op fail(code: Int) -> Int {
      let _ = resume(());
      return code;
    }
  } in {
    let _ = perform f.fail(1);
    0
  }
}
"#,
            "E-CFL-Violation",
        ),
        (
            "resume outside handler",
            "fn bad() -> Int { return resume(1); }",
            "E-Effect-ResumeOutsideHandler",
        ),
    ];

    for (label, src, expected_code) in cases {
        let prog = parse_program(src).unwrap_or_else(|e| panic!("parse failed for {label}: {e}"));
        let chk = check_program(&prog);
        assert!(
            chk.diagnostics.iter().any(|d| d.code == *expected_code),
            "case `{label}` expected diagnostic `{expected_code}`, got: {:?}",
            chk.diagnostics
        );
    }
}

#[test]
fn wave4_roast4_soundness_a1_to_a6_and_u64_max_parity() {
    let root = repo_root();

    // 1. Verify all 5 new Wave 4 adversarial `.qme` files (33..37) are hard-rejected with exact expected codes!
    let adv_files: &[(&str, &[&str])] = &[
        (
            "examples/adversarial/33_handler_smt_ex_falso.qme",
            &["E-SMT-Refuted", "E-SMT-RefinementFailed"],
        ),
        (
            "examples/adversarial/34_handler_linear_capture_double_resume.qme",
            &["E-Mode-Capture", "E-CFL-Violation"],
        ),
        (
            "examples/adversarial/35_io_in_spec_obs_pure.qme",
            &[
                "E-FireTriangle",
                "E-Obs0-Isolation",
                "E-Effect-Undeclared",
            ],
        ),
        (
            "examples/adversarial/36_loop_if_linear_leak.qme",
            &["E-QTT-LinearLoop", "E-QTT-Linearity", "E-QTT-LinearDrop"],
        ),
        (
            "examples/adversarial/37_multishot_side_effect.qme",
            &["E-CFL-MultishotSideEffect"],
        ),
    ];

    for &(rel_path, expected_codes) in adv_files {
        let src = fs::read_to_string(root.join(rel_path))
            .unwrap_or_else(|e| panic!("read {rel_path}: {e}"));
        let prog = parse_program(&src).unwrap_or_else(|e| panic!("parse {rel_path}: {e}"));
        let chk = check_program(&prog);
        for &code in expected_codes {
            assert!(
                chk.diagnostics.iter().any(|d| d.code == code),
                "{rel_path} expected `{code}`, got diagnostics: {:?}",
                chk.diagnostics
            );
        }
    }

    // 2. A5: FieldAssign rejects BOTH `mut` aliased AND immutable `unique`, AND enforces refined field types!
    let field_assign_cases: &[(&str, &str, &str)] = &[
        (
            "mut aliased struct field mutation rejected",
            r#"
struct Boxed { x: Int }
fn bad() -> Int {
  let mut b: Boxed = Boxed { x: 1 };
  b.x = 7;
  return b.x;
}
"#,
            "E-Mode-AliasedMutation",
        ),
        (
            "immutable unique struct field mutation rejected",
            r#"
struct Boxed { x: Int }
fn bad() -> Int {
  let b: unique Boxed = Boxed { x: 1 };
  b.x = 9;
  return b.x;
}
"#,
            "E-Mode-AliasedMutation",
        ),
        (
            "refined struct field assignment rejects invalid value",
            r#"
struct Pos { x: { v: Int | v > 0 } }
fn bad() -> Int {
  let mut p: unique Pos = Pos { x: 5 };
  p.x = -1;
  return p.x;
}
"#,
            "E-SMT-RefinementFailed",
        ),
    ];
    for (label, src, expected_code) in field_assign_cases {
        let prog = parse_program(src).unwrap_or_else(|e| panic!("parse {label}: {e}"));
        let chk = check_program(&prog);
        assert!(
            chk.diagnostics.iter().any(|d| d.code == *expected_code),
            "case `{label}` expected `{expected_code}`, got: {:?}",
            chk.diagnostics
        );
    }

    // 3. A5: U64::MAX literal compiles cleanly in rustc `-O3` and compares `0 < big == true`!
    let u64_src = r#"
fn check_u64_max() -> (U64, Bool) {
  let big: U64 = 18446744073709551615;
  return (big, 0 < big);
}
"#;
    let u64_prog = parse_program(u64_src).expect("parse u64_max");
    let u64_chk = check_program(&u64_prog);
    assert!(
        u64_chk.diagnostics.is_empty(),
        "u64_max diagnostics: {:?}",
        u64_chk.diagnostics
    );
    let eval_u64 = eval_program_fn(&u64_prog, "check_u64_max", vec![], false).expect("eval u64");
    assert_eq!(
        eval_u64.result,
        Ok(EvalValue::Tuple(vec![
            EvalValue::Int(u64::MAX as i128),
            EvalValue::Bool(true),
        ]))
    );
    let emitted_u64 =
        emit_rust_from_source(u64_src, &RustCodegenOptions::default()).expect("emit u64");
    let u64_driver = format!(
        "{}\nfn main() {{\n    assert_eq!(check_u64_max(), (u64::MAX, true));\n    println!(\"U64_MAX_OK\");\n}}\n",
        emitted_u64.rust_source
    );
    let (_bin, stdout) = compile_and_run_rust(&u64_driver, "u64_max_check", "3");
    assert!(stdout.contains("U64_MAX_OK"));
    println!("[M4W4 Receipt] Roast #4 Track A1-A6 adversarial regressions (33..37) + U64::MAX `-O3` parity PASS!");
}

#[test]
fn wave45_roast5_r5_3_to_r5_6_regressions() {
    let must_reject: &[(&str, &str, &str)] = &[
        (
            "R5-3a: post-body SMT fact must not leak into handler clause (blocks ex-falso)",
            r#"
effect Step : LinearOneShot { op step() -> Int }
fn pwn_post_body_smt() -> Int {
  let mut y: Int = 0;
  provide h : Cap<Step> with {
    op step() -> Int {
      if y == 0 {
        proof { assert 0 == 1; }
      }
      return y;
    }
  } in {
    let v: Int = perform h.step();
    y = 1;
    v
  }
}
"#,
            "E-SMT-Refuted",
        ),
        (
            "R5-3b: Expr::Match must invalidate mutated variables in smt_facts (blocks ex-falso)",
            r#"
fn pwn_match_smt(b: Bool) -> Int {
  let mut x: Int = 0;
  let _r: Int = match b {
    true => { x = 1; 0 },
    false => 0,
  };
  if x == 1 {
    proof { assert 0 == 1; }
  }
  return x;
}
"#,
            "E-SMT-Refuted",
        ),
        (
            "R5-4a: transitive print_* wrapper rejected inside Multishot body",
            r#"
effect Choice : Multishot { op flip() -> Bool }
fn sneaky_log(x: Int) -> Int {
  print_int(x);
  return x;
}
fn pwn_multishot_wrapper() -> Int {
  provide c : Cap<Choice> with {
    op flip() -> Bool {
      let a: Int = resume(true);
      let b: Int = resume(false);
      return a + b;
    }
  } in {
    let _k: Int = sneaky_log(777);
    let f: Bool = perform c.flip();
    if f { 1 } else { 0 }
  }
}
"#,
            "E-CFL-MultishotSideEffect",
        ),
        (
            "R5-4b: direct print_int and transitive wrapper rejected in obs, spec, and defeq",
            r#"
fn sneaky_print(x: Int) -> Int {
  print_int(x);
  return x;
}
spec BadSpec {
  predicate leaks(x: Int) := sneaky_print(x) == x;
}
fn bad_obs_and_defeq(x: Int) -> Int {
  obs { #probe(print_int(x)); #probe(sneaky_print(x)); }
  proof { defeq(sneaky_print(x), x); }
  return x;
}
"#,
            "E-FireTriangle",
        ),
        (
            "R5-4c: print_int in obs rejected with E-Obs0-Isolation",
            r#"
fn bad_obs_print(x: Int) -> Int {
  obs { #probe(print_int(x)); }
  return x;
}
"#,
            "E-Obs0-Isolation",
        ),
        (
            "R5-5a: FieldAssign on 1 unique once struct must not satisfy must-use consumption",
            r#"
struct Boxed { x: Int }
fn pwn_field_drop() -> Int {
  let mut b: 1 unique once Boxed = Boxed { x: 1 };
  b.x = 2;
  return 0;
}
"#,
            "E-QTT-LinearDrop",
        ),
        (
            "R5-5b: IndexAssign on 1 unique once Array must not satisfy must-use consumption",
            r#"
fn pwn_index_drop() -> Int {
  let mut a: 1 unique once Array<Int, 4> = Array::fill(4, 1);
  a[0] = 2;
  return 0;
}
"#,
            "E-QTT-LinearDrop",
        ),
        (
            "R5-6a: AbortiveOneShot handler clause cannot capture unique binding",
            r#"
effect Fail : AbortiveOneShot { op abort() -> () }
fn take_arr(a: unique Array<Int, 4>) -> Int {
  return a[0];
}
fn pwn_abort_unique_capture() -> Int {
  let a: unique Array<Int, 4> = Array::fill(4, 7);
  provide f : Cap<Fail> with {
    op abort() -> Int {
      return a[0];
    }
  } in {
    let _k: Int = take_arr(a);
    let _ = perform f.abort();
    0
  }
}
"#,
            "E-Mode-Capture",
        ),
    ];

    for (label, src, expected_code) in must_reject {
        let prog = parse_program(src).unwrap_or_else(|e| panic!("parse {label}: {e}"));
        let chk = check_program(&prog);
        assert!(
            chk.diagnostics.iter().any(|d| d.code == *expected_code),
            "case `{label}` expected `{expected_code}`, got: {:?}",
            chk.diagnostics
        );
    }

    // R5-6b: Valid mutually-exclusive `match` arms each calling `resume(...)` once in `LinearOneShot` MUST PASS!
    let valid_match_resume = r#"
effect Pick : LinearOneShot { op choose(b: Bool) -> Int }
fn ok_match_resume(flag: Bool) -> Int {
  provide p : Cap<Pick> with {
    op choose(b: Bool) -> Int {
      match b {
        true => resume(10),
        false => resume(20),
      }
    }
  } in {
    perform p.choose(flag)
  }
}
"#;
    let prog = parse_program(valid_match_resume).expect("parse ok_match_resume");
    let chk = check_program(&prog);
    assert!(
        chk.diagnostics.is_empty(),
        "R5-6b valid match resume in LinearOneShot should have 0 diagnostics, got: {:?}",
        chk.diagnostics
    );
    let t_eval = eval_program_fn(&prog, "ok_match_resume", vec![EvalValue::Bool(true)], false)
        .expect("eval true");
    let f_eval = eval_program_fn(&prog, "ok_match_resume", vec![EvalValue::Bool(false)], false)
        .expect("eval false");
    assert_eq!(t_eval.result, Ok(EvalValue::Int(10)));
    assert_eq!(f_eval.result, Ok(EvalValue::Int(20)));
    println!("[M4W4.5 Receipt] Roast #5 R5-3..R5-6 regressions (all 8 exploits blocked + valid match resume accepted) PASS!");
}


