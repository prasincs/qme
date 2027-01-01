// Hand-written Rust baseline for `examples/blood_json_parser.qme`.
//
// It validates RFC 8259 JSON exactly as strictly as the QME parser (same grammar states, same
// number and string rules, same counts), so the `JSON_BENCH` ratio compares two programs that
// do the same work. `upstream_json.rs` runs it over JSONTestSuite and requires it to agree
// with the QME parser on every file; `m4_user_handlers_and_io.rs` embeds it in the benchmark.
// Shared by `include!` / `include_str!`, so it must stay a self-contained item.

/// Returns `(objects, arrays, strings, numbers, valid)`; counts stop at the first error.
pub fn rust_ref_parse_json(src: &str) -> (i64, i64, i64, i64, bool) {
    #[derive(Clone, Copy, PartialEq)]
    enum Expect {
        Value,
        ValueOrClose,
        Key,
        KeyOrClose,
        Colon,
        CommaOrClose,
        End,
    }
    #[derive(Clone, Copy, PartialEq)]
    enum Frame {
        Object,
        Array,
    }

    fn skip_digits(bytes: &[u8], mut pos: usize) -> usize {
        while pos < bytes.len() && bytes[pos].is_ascii_digit() {
            pos += 1;
        }
        pos
    }

    // `-`? (`0` | [1-9][0-9]*) (`.` [0-9]+)? ([eE] [+-]? [0-9]+)?
    fn scan_number(bytes: &[u8], mut pos: usize) -> Option<usize> {
        if bytes.get(pos) == Some(&b'-') {
            pos += 1;
        }
        if bytes.get(pos) == Some(&b'0') {
            pos += 1;
        } else {
            let end = skip_digits(bytes, pos);
            if end == pos {
                return None;
            }
            pos = end;
        }
        if bytes.get(pos) == Some(&b'.') {
            let end = skip_digits(bytes, pos + 1);
            if end == pos + 1 {
                return None;
            }
            pos = end;
        }
        if matches!(bytes.get(pos), Some(b'e' | b'E')) {
            pos += 1;
            if matches!(bytes.get(pos), Some(b'+' | b'-')) {
                pos += 1;
            }
            let end = skip_digits(bytes, pos);
            if end == pos {
                return None;
            }
            pos = end;
        }
        Some(pos)
    }

    // Body of a string, starting just after the opening quote.
    fn scan_string(bytes: &[u8], mut pos: usize) -> Option<usize> {
        while pos < bytes.len() {
            let ch = bytes[pos];
            if ch > b'\\' {
                pos += 1;
                continue;
            }
            if ch == b'"' {
                return Some(pos + 1);
            }
            if ch < b' ' {
                return None;
            }
            if ch == b'\\' {
                pos += 1;
                match *bytes.get(pos)? {
                    b'u' => {
                        let hex = bytes.get(pos + 1..pos + 5)?;
                        if !hex.iter().all(u8::is_ascii_hexdigit) {
                            return None;
                        }
                        pos += 5;
                        continue;
                    }
                    b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't' => {}
                    _ => return None,
                }
            }
            pos += 1;
        }
        None
    }

    let bytes = src.as_bytes();
    let n = bytes.len();
    let mut pos = 0usize;
    let (mut objs, mut arrs, mut strs, mut nums) = (0i64, 0i64, 0i64, 0i64);
    let mut stack: Vec<Frame> = Vec::new();
    let mut expect = Expect::Value;
    let mut valid = true;

    while pos < n {
        let b = bytes[pos];
        let accepts_value = matches!(expect, Expect::Value | Expect::ValueOrClose);
        match b {
            b' ' | b'\t' | b'\n' | b'\r' => pos += 1,
            b'{' | b'[' => {
                if !accepts_value {
                    valid = false;
                    break;
                }
                if b == b'{' {
                    objs += 1;
                    stack.push(Frame::Object);
                    expect = Expect::KeyOrClose;
                } else {
                    arrs += 1;
                    stack.push(Frame::Array);
                    expect = Expect::ValueOrClose;
                }
                pos += 1;
            }
            b'}' | b']' => {
                let (frame, open_state) = if b == b'}' {
                    (Frame::Object, Expect::KeyOrClose)
                } else {
                    (Frame::Array, Expect::ValueOrClose)
                };
                if (expect != open_state && expect != Expect::CommaOrClose)
                    || stack.pop() != Some(frame)
                {
                    valid = false;
                    break;
                }
                expect = if stack.is_empty() { Expect::End } else { Expect::CommaOrClose };
                pos += 1;
            }
            b':' => {
                if expect != Expect::Colon {
                    valid = false;
                    break;
                }
                expect = Expect::Value;
                pos += 1;
            }
            b',' => {
                if expect != Expect::CommaOrClose {
                    valid = false;
                    break;
                }
                expect = if stack.last() == Some(&Frame::Object) { Expect::Key } else { Expect::Value };
                pos += 1;
            }
            b'"' => {
                strs += 1;
                if matches!(expect, Expect::Key | Expect::KeyOrClose) {
                    expect = Expect::Colon;
                } else if accepts_value {
                    expect = if stack.is_empty() { Expect::End } else { Expect::CommaOrClose };
                } else {
                    valid = false;
                    break;
                }
                match scan_string(bytes, pos + 1) {
                    Some(end) => pos = end,
                    None => {
                        valid = false;
                        break;
                    }
                }
            }
            _ => {
                if !accepts_value {
                    valid = false;
                    break;
                }
                expect = if stack.is_empty() { Expect::End } else { Expect::CommaOrClose };
                if b == b'-' || b.is_ascii_digit() {
                    nums += 1;
                    match scan_number(bytes, pos) {
                        Some(end) => pos = end,
                        None => {
                            valid = false;
                            break;
                        }
                    }
                } else if bytes[pos..].starts_with(b"true") || bytes[pos..].starts_with(b"null") {
                    pos += 4;
                } else if bytes[pos..].starts_with(b"false") {
                    pos += 5;
                } else {
                    valid = false;
                    break;
                }
            }
        }
    }
    (objs, arrs, strs, nums, valid && expect == Expect::End && stack.is_empty())
}
