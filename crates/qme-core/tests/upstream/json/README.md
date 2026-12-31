# JSONTestSuite (vendored test data)

- Upstream: https://github.com/nst/JSONTestSuite, directory `test_parsing/`
- Commit: `1ef36fa01286573e846ac449e8683f8833c5b26a`
- Licence: MIT (below)

`y_*` must be accepted, `n_*` must be rejected, `i_*` are implementation-defined.
Files are unmodified. Used by `crates/qme-core/tests/upstream_json.rs`.

Two large files are not vendored; the test regenerates them byte for byte:

- `n_structure_100000_opening_arrays.json`: `[` repeated 100000 times
- `n_structure_open_array_object.json`: `[{"":` repeated 50000 times, then a newline

## Licence

```
MIT License

Copyright (c) 2016 Nicolas Seriot

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```
