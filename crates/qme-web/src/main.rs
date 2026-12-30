//! Browser Wasm entrypoint for `qme-web`.

#![forbid(unsafe_code)]

fn main() {
    qme_web::mount_app();
}
