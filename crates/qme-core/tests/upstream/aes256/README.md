# AES-256 known-answer vectors

| File | Origin |
| :--- | :--- |
| `ECB{GFSbox,KeySbox,VarKey,VarTxt,MMT}256.rsp` | NIST AESAVS (CAVS 11.1) `KAT_AES` / `aesmmt` sets, fetched unmodified from the `pyca/cryptography` mirror, `vectors/cryptography_vectors/ciphers/AES/ECB/` on `main`. NIST vectors are U.S. government works in the public domain. |
| `nessie_aes256.txt` | `tests/data/aes256.blb` of the RustCrypto `aes` 0.9.4 crate (MIT OR Apache-2.0), which takes them from the NESSIE project; decoded to text. |

`upstream_aes256.rs` also cross-checks every vector against `aes::Aes256`.
