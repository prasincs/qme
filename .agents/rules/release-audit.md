---
trigger: model_decision
description: Apply before freezing specs/, closing a milestone (M0-M3), or preparing a release audit or walkthrough.md to verify frozen hashes, Three-Gate receipts, decision log currency, and anti-cheat hygiene.
---
# Core-QME Milestone & Release Audit Checklist

Run this audit across both Antigravity Desktop App and CLI (`agy`) before freezing specs or signing off on any milestone:

1. **Governance & Anti-Cheat Integrity:** Run `cargo run -p qme-harness -- check-governance` and confirm `AGENTS.md` is `<1,500` tokens, `.agents/rules/*.md` are flat 1-level with valid `snake_case` `trigger`, `.agents/hooks.json` fails closed, and `docs/research_baseline.md` & `LICENSE` are unmodified.
2. **Spec Freeze State Check:**
   - **During M0 (pre-freeze):** Confirm `specs/SHA256SUMS` does **NOT** exist yet so human review & `/grill-me` precede freezing.
   - **M1–M3 (post-freeze):** Confirm `specs/SHA256SUMS` verifies cleanly against `specs/` and `benchmarks/frozen/` with zero unapproved edits.
3. **Three-Gate Receipts:** Verify Gate 1 (0 counterexamples), Gate 2 (0 `sorry`/banned tokens, axioms subset of `{propext, Quot.sound, Classical.choice}`, non-empty `leanexport` stderr rejected, comparator/`--compare` passed, pinned `doppio` SHA-256 & `TracerPid == 0`), and Gate 3 thresholds in `benchmarks/frozen/benchmark_targets.toml`.
4. **Semantic Zoom & Visual Audit:** Verify 100% explicit `TI`/`TS`/`LIVE` badges (flagging any `TI` warning prominently), `L0 <= L3` compression ratio (M3 `>=10x`), and fresh pure-Rust SVG/HTML artifacts linked in `walkthrough.md`.
5. **Decision & Tradeoff Log Currency:** Confirm any new architectural tradeoff or backtrack made during the milestone is recorded in `@docs/decisions.md` with Decision ID/Status, Context & Tradeoff, Backtrack Triggers, and Migration Path.
