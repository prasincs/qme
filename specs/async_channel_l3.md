# Core-QME M3 Case Study: L3 Bounded FIFO Channel Specification

> **Status:** FROZEN — Stage A (Human-Approved after `/grill-me` Audit & `ADR-013` Hardening; locked by `specs/SHA256SUMS`)
> **Zoom Layer:** `L3` (Top-Level Pure Functional Specification over `Seq<T>`)
> **Concurrency Model:** Cooperative fiber-scheduled colorless-async (`ADR-003`)
> **Target Composite Liveness Badge:** `LIVE` (`L0 ⊑_{TS..LIVE} L1 ⊑_{LIVE} L2 ⊑_{LIVE} L3`)

## 1. Concise L3 Specification (~20 Lines)

```core-qme
spec module AsyncChannelL3<T, cap: Nat> where cap > 0 {
  state { buf: Seq<T>, closed: Bool }
  invariant capacity_bound: buf.len() <= cap

  op send(tx: once Sender<T>, v: T) -> (once Sender<T>, Result<(), Closed(T)>)
    ensures if old(closed) { buf == old(buf) && closed && res == Err(Closed(v)) }
            else { old(buf.len()) < cap && buf == old(buf).push_back(v) && res == Ok(()) }

  op recv(rx: once Receiver<T>) -> (once Receiver<T>, Option<T>)
    ensures if old(buf.len()) > 0 {
              buf == old(buf).tail() && res == Some(old(buf).head())
            } else { old(closed) && buf == Seq::empty() && res == None }

  op close_tx(tx: once Sender<T>) -> ()        ensures closed == true && buf == old(buf)
  op close_rx(rx: once Receiver<T>) -> Seq<T>  ensures closed == true && buf == Seq::empty() && res == old(buf)
}
```

## 2. Mandatory Obligations Across `L0 ⊑ L1 ⊑ L2 ⊑ L3`

1. **FIFO, Capacity & Linear Payload Safety:** `0 <= buf.len() <= cap` holds at every observable transition; elements are dequeued in strict FIFO order without loss or duplication while open, and `close_rx` returns all remaining buffered elements as `Seq<T>` so linear `once` payloads (e.g., `AsyncChannelL3<once Fd, 4>`) are never silently dropped (`ADR-013`).
2. **Zero-Leak `once` Handle Obligation (Asymmetric Mode Collapse):** Both `Sender<T>` and `Receiver<T>` carry future mode `once` (QTT grade `1`). Every normal exit AND every abortive/cancellation path under $F^\circ_{\text{eff}}$ MUST consume or lexically discharge (`defer close_tx` / `defer close_rx`) both handles—neither handle may be duplicated or silently dropped.
3. **Fair-Scheduler Liveness Contract (`LIVE`):** Under a fair cooperative scheduler (Lion-style ghost event log + acceptance/fulfillment tokens):
   - Every pending `send(v)` eventually completes (`Ok(())` or `Err(Closed(v))`) whenever a receiver drains or closes the channel.
   - Every pending `recv()` eventually completes (`Some(v)` or `None`) whenever a sender pushes or closes the channel.
   - `L0 ⊑ L1` MUST carry badge `≥ TS` (verified terminating ring-buffer indexing + Perceus reuse), ensuring composite `L0 ⊑ L3` validly earns `LIVE` without divergence laundering.
4. **Zoom Compression Target:** `L0 LOC / L3 LOC >= 10.0` (verified in Gate 3; see `benchmarks/frozen/benchmark_targets.toml`).
