//! CLI entrypoint for `qme-viz` (`--demo-html <path>`).

#![forbid(unsafe_code)]

use qme_core::zoom::{LivenessBadge, canonical_m3_channel_zoom_edges, verify_zoom_chain};
use qme_viz::render_m0_demo_html;
use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() || args.iter().any(|a| a == "-h" || a == "--help") {
        println!("Core-QME Pure-Rust Grade-0 Visualizer (M0 Headless SVG/HTML Exporter)");
        println!("Usage:");
        println!("  qme-viz --demo-html <output-path>");
        return ExitCode::SUCCESS;
    }

    if args.len() == 2 && args[0] == "--demo-html" {
        let out_path = PathBuf::from(&args[1]);
        let chain = match verify_zoom_chain(
            canonical_m3_channel_zoom_edges(),
            LivenessBadge::Live,
            true,
        ) {
            Ok(c) => c,
            Err(err) => {
                eprintln!("qme-viz error: failed to verify canonical zoom chain: {err}");
                return ExitCode::FAILURE;
            }
        };
        let html = render_m0_demo_html(&chain);
        if let Some(parent) = out_path.parent()
            && !parent.as_os_str().is_empty()
            && let Err(err) = fs::create_dir_all(parent)
        {
            eprintln!("qme-viz error: failed to create parent directory: {err}");
            return ExitCode::FAILURE;
        }
        if let Err(err) = fs::write(&out_path, html.as_bytes()) {
            eprintln!("qme-viz error: failed to write {}: {err}", out_path.display());
            return ExitCode::FAILURE;
        }
        println!(
            "qme-viz: wrote pure-Rust Grade-0 HTML/SVG snapshot to {} ({} bytes, composite badge: {})",
            out_path.display(),
            html.len(),
            chain.composite_badge()
        );
        return ExitCode::SUCCESS;
    }

    eprintln!("qme-viz error: unrecognized arguments: {args:?}");
    eprintln!("Run `qme-viz --help` for usage.");
    ExitCode::FAILURE
}
