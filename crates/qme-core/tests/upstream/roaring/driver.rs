// Body of `fn main()` appended to the Rust emitted from `examples/roaring_bitmap.qme`.
//
// A line protocol: one command per stdin line, one line of space-separated integers back.
// This file only moves data between the test process and the compiled QME functions; every
// bitmap operation is a call to an `rb_*` function emitted from the `.qme` source.
use std::collections::HashMap;
use std::io::{BufRead, Write};

fn out_list(out: &mut Vec<i128>, ok: bool, v: i128) {
    out.push(i128::from(ok));
    out.push(v);
}

let stdin = std::io::stdin();
let stdout = std::io::stdout();
let mut maps: HashMap<i128, RoaringBitmap> = HashMap::new();
let mut iters: HashMap<i128, (i128, RbIter)> = HashMap::new();
for line in stdin.lock().lines() {
    let line = line.expect("read command");
    let mut parts = line.split_ascii_whitespace();
    let cmd = parts.next().expect("command").to_string();
    let a: Vec<i128> = parts.map(|p| p.parse().expect("integer argument")).collect();
    let mut out: Vec<i128> = Vec::new();
    match cmd.as_str() {
        "new" => {
            maps.insert(a[0], rb_new());
        }
        "full" => {
            maps.insert(a[0], rb_full());
        }
        // Insert, one at a time and in order, every value of the inclusive ranges `lo hi ...`.
        "collect" => {
            let mut b = rb_new();
            for pair in a[1..].chunks(2) {
                for v in pair[0]..=pair[1] {
                    b = rb_insert(b, v).1;
                }
            }
            maps.insert(a[0], b);
        }
        "sorted" => {
            let mut vals: Vec<i128> = Vec::new();
            for pair in a[1..].chunks(2) {
                vals.extend(pair[0]..=pair[1]);
            }
            let (ok, b) = rb_from_sorted(vals.len() as i128, &vals);
            out.push(i128::from(ok));
            maps.insert(a[0], b);
        }
        "insert" => {
            let b = maps.remove(&a[0]).expect("slot");
            let (added, b) = rb_insert(b, a[1]);
            maps.insert(a[0], b);
            out.push(i128::from(added));
        }
        "remove" => {
            let b = maps.remove(&a[0]).expect("slot");
            let (removed, b) = rb_remove(b, a[1]);
            maps.insert(a[0], b);
            out.push(i128::from(removed));
        }
        "irange" | "rrange" => {
            let b = maps.remove(&a[0]).expect("slot");
            let (n, b) = if cmd == "irange" {
                rb_insert_range(b, a[1], a[2])
            } else {
                rb_remove_range(b, a[1], a[2])
            };
            maps.insert(a[0], b);
            out.push(n);
        }
        "contains" => out.push(i128::from(rb_contains(&maps[&a[0]], a[1]))),
        "crange" => out.push(i128::from(rb_contains_range(&maps[&a[0]], a[1], a[2]))),
        "card" => out.push(rb_range_cardinality(&maps[&a[0]], a[1], a[2])),
        "bounds" => {
            let (status, lo, hi) = rb_bounds(a[0], a[1], a[2], a[3]);
            out.extend([status, lo, hi]);
        }
        "len" => out.push(rb_len(&maps[&a[0]])),
        "empty" => out.push(i128::from(rb_is_empty(&maps[&a[0]]))),
        "min" => {
            let (ok, v) = rb_min(&maps[&a[0]]);
            out_list(&mut out, ok, v);
        }
        "max" => {
            let (ok, v) = rb_max(&maps[&a[0]]);
            out_list(&mut out, ok, v);
        }
        "rank" => out.push(rb_rank(&maps[&a[0]], a[1])),
        "select" => {
            let (ok, v) = rb_select(&maps[&a[0]], a[1]);
            out_list(&mut out, ok, v);
        }
        "and" | "or" | "sub" | "xor" => {
            let (x, y) = (&maps[&a[1]], &maps[&a[2]]);
            let r = match cmd.as_str() {
                "and" => rb_and(x, y),
                "or" => rb_or(x, y),
                "sub" => rb_sub(x, y),
                _ => rb_xor(x, y),
            };
            maps.insert(a[0], r);
        }
        "oplens" => {
            let (x, y) = (&maps[&a[0]], &maps[&a[1]]);
            out.extend([
                rb_intersection_len(x, y),
                rb_union_len(x, y),
                rb_difference_len(x, y),
                rb_symmetric_difference_len(x, y),
            ]);
        }
        "subset" => out.push(i128::from(rb_is_subset(&maps[&a[0]], &maps[&a[1]]))),
        "disjoint" => out.push(i128::from(rb_is_disjoint(&maps[&a[0]], &maps[&a[1]]))),
        "eq" => out.push(i128::from(rb_eq(&maps[&a[0]], &maps[&a[1]]))),
        "clone" => {
            let r = rb_clone(maps[&a[1]].clone());
            maps.insert(a[0], r);
        }
        "optimize" => {
            let (changed, b) = rb_optimize(&maps[&a[0]]);
            maps.insert(a[0], b);
            out.push(i128::from(changed));
        }
        "rmrun" => {
            let (changed, b) = rb_remove_run_compression(&maps[&a[0]]);
            maps.insert(a[0], b);
            out.push(i128::from(changed));
        }
        "stats" => {
            let (n, values) = rb_statistics(&maps[&a[0]], a[1]);
            out.extend([n, values]);
        }
        // Raw representation: per container `key kind stored_count payload_len payload...`.
        "dump" => {
            let b = &maps[&a[0]];
            assert!(b.n as usize == b.keys.len() && b.n as usize == b.conts.len());
            for (key, c) in b.keys.iter().zip(&b.conts) {
                let (kind, count, payload) = match c {
                    Container::ArrayC(len, vals) => (0, *len, vals),
                    Container::BitmapC(card, words) => (1, *card, words),
                    Container::RunC(n_runs, intervals) => (2, *n_runs, intervals),
                };
                out.extend([*key, kind, count, payload.len() as i128]);
                out.extend(payload.iter().copied());
            }
        }
        "append" => {
            let b = maps.remove(&a[0]).expect("slot");
            let (ok, count, b) = rb_append(b, (a.len() - 1) as i128, &a[1..]);
            maps.insert(a[0], b);
            out_list(&mut out, ok, count);
        }
        "lsb0" => {
            let b = rb_from_lsb0_bytes(a[1], (a.len() - 2) as i128, &a[2..]);
            maps.insert(a[0], b);
        }
        "sersize" => out.push(rb_serialized_size(maps[&a[0]].clone())),
        "serialize" => {
            let (n, bytes) = rb_serialize(maps[&a[0]].clone());
            assert_eq!(n as usize, bytes.len());
            out = bytes;
        }
        "deserialize" => {
            let (ok, b) = rb_deserialize((a.len() - 1) as i128, &a[1..]);
            out.push(i128::from(ok));
            maps.insert(a[0], b);
        }
        // Iterators: `iter <it> <slot>`, then commands on `<it>`.
        "iter" => {
            iters.insert(a[0], (a[1], rb_iter()));
        }
        "ilen" | "inext" | "inextback" | "iadvance" | "iadvanceback" | "inth" | "inthback"
        | "irangenext" | "irangeback" | "imany" | "iskip" | "idrain" | "idrainback"
        | "ioutsidein" => {
            let (slot, mut it) = iters.remove(&a[0]).expect("iterator");
            let b = &maps[&slot];
            match cmd.as_str() {
                "ilen" => out.push(rb_iter_len(b, &it)),
                "inext" | "inextback" => {
                    let (ok, v, rest) = if cmd == "inext" {
                        rb_iter_next(b, it)
                    } else {
                        rb_iter_next_back(b, it)
                    };
                    it = rest;
                    out_list(&mut out, ok, v);
                }
                "iadvance" => it = rb_iter_advance_to(it, a[1]),
                "iadvanceback" => it = rb_iter_advance_back_to(it, a[1]),
                "inth" | "inthback" => {
                    let (ok, v, rest) = if cmd == "inth" {
                        rb_iter_nth(b, it, a[1])
                    } else {
                        rb_iter_nth_back(b, it, a[1])
                    };
                    it = rest;
                    out_list(&mut out, ok, v);
                }
                "irangenext" | "irangeback" => {
                    let (ok, lo, hi, rest) = if cmd == "irangenext" {
                        rb_iter_next_range(b, it)
                    } else {
                        rb_iter_next_range_back(b, it)
                    };
                    it = rest;
                    out.extend([i128::from(ok), lo, hi]);
                }
                "imany" => {
                    let (n, buf, rest) = rb_iter_next_many(b, it, a[1]);
                    it = rest;
                    out.extend(buf[..n as usize].iter().copied());
                }
                // Repeated `next` calls: `iskip` discards up to `a[1]`, the rest collect.
                "iskip" => {
                    for _ in 0..a[1] {
                        let (ok, _, rest) = rb_iter_next(b, it);
                        it = rest;
                        if !ok {
                            break;
                        }
                    }
                }
                "idrain" | "idrainback" => loop {
                    let (ok, v, rest) = if cmd == "idrain" {
                        rb_iter_next(b, it)
                    } else {
                        rb_iter_next_back(b, it)
                    };
                    it = rest;
                    if !ok {
                        break;
                    }
                    out.push(v);
                },
                // Alternate `next` and `next_back` until exhausted.
                _ => {
                    let mut front = true;
                    loop {
                        let (ok, v, rest) = if front {
                            rb_iter_next(b, it)
                        } else {
                            rb_iter_next_back(b, it)
                        };
                        it = rest;
                        if !ok {
                            break;
                        }
                        out.push(v);
                        front = !front;
                    }
                }
            }
            iters.insert(a[0], (slot, it));
        }
        other => panic!("unknown command {other}"),
    }
    let text: Vec<String> = out.iter().map(ToString::to_string).collect();
    let mut lock = stdout.lock();
    writeln!(lock, "{}", text.join(" ")).expect("write reply");
    lock.flush().expect("flush reply");
}
