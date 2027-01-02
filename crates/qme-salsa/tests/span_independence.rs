//! The engine checks definitions with their spans stripped, so a verdict must not depend on them.

use qme_core::lang::{Program, check_program, parse_program};
use qme_salsa::canonical::strip_spans_item;
use std::path::{Path, PathBuf};

fn programs(dir: &Path) -> Vec<PathBuf> {
    let entries = std::fs::read_dir(dir).expect("read examples");
    let mut paths: Vec<PathBuf> = entries.map(|e| e.expect("entry").path()).collect();
    paths.sort();
    paths
        .into_iter()
        .flat_map(|p| if p.is_dir() { programs(&p) } else { vec![p] })
        .filter(|p| p.extension().is_some_and(|ext| ext == "qme"))
        .collect()
}

/// The diagnostic codes and number of proofs, which is all that stripping may not change.
fn verdict(program: &Program) -> (Vec<String>, usize) {
    let report = check_program(program);
    let codes = report.diagnostics.iter().map(|d| d.code.to_string()).collect();
    (codes, report.smt_discharged)
}

fn stripped(program: &Program) -> Program {
    Program { items: program.items.iter().map(strip_spans_item).collect(), ..program.clone() }
}

#[test]
fn every_example_has_the_same_verdict_without_spans() {
    let all = programs(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples"));
    assert!(all.len() > 100, "found only {} programs", all.len());
    let workers = std::thread::available_parallelism().map_or(1, usize::from);
    std::thread::scope(|scope| {
        for chunk in all.chunks(all.len().div_ceil(workers)) {
            scope.spawn(move || {
                for path in chunk {
                    let source = std::fs::read_to_string(path).expect("read program");
                    let Ok(program) = parse_program(&source) else { continue };
                    assert_eq!(verdict(&program), verdict(&stripped(&program)), "{}", path.display());
                }
            });
        }
    });
}

/// Two literals of the same shape must not be taken for each other, in either direction.
#[test]
fn literals_are_told_apart_without_spans() {
    let accepts = |first: &str, second: &str| {
        let source = format!(
            "fn f(small: Int, big: {{ v: Int | v >= 100 }}) -> Int {{
               let p: (Array<{{ v: Int | v >= 100 }}, 1>, Array<{{ v: Int | v >= 100 }}, 1>) =
                 ([{first}], [{second}]);
               return 0; }}"
        );
        verdict(&stripped(&parse_program(&source).expect("parses"))).0.is_empty()
    };
    assert!(accepts("big", "big"));
    assert!(!accepts("small", "big"));
    assert!(!accepts("big", "small"));
}
