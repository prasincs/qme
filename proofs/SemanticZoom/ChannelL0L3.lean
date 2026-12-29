/-!
# M3 Case Study: Concrete Ring-Buffer (`L0`) to Functional `Seq` (`L3`) Refinement

Mechanizes the concrete `L0 ⊑ L3` Event-B gluing invariant and functional refinement
for Core-QME's flagship M3 bounded FIFO channel (`specs/async_channel_l3.md`, `ADR-013`):
- Concrete circular ring buffer `RingL0` (`buf`, `cap`, `head`, `tail`, `count`, `closed`)
  matching `examples/async_channel_l3.qme` lines 21 & 200 with explicit mutable `tail`
  and circular invariant `tail_eq : tail = (head + count) % cap`.
- Concrete gluing projection `gluingSeq` mapping the circular slice `[head .. head+count) mod cap`
  to a pure mathematical `List Nat`.
- Concrete operations `sendL0` (writing at `tail % cap` and advancing `tail := (tail + 1) % cap`),
  `sendL0Res`, `recvL0` (advancing `head := (head + 1) % cap` while preserving `tail`),
  `closeTxL0`, and iterative FIFO drain `closeRxL0` (via `drainLoop`, resetting `head := 0`,
  `tail := 0`, `count := 0`, guaranteeing zero linear `once` payload loss).
- Abstract functional channel `ChannelL3` (`seq`, `cap`, `closed`) and operations
  `sendL3`, `recvL3`, `closeTxL3`, `closeRxL3`.
- Machine-checked inductive refinement & `tail_eq` preservation theorems across circular wrap-around.
-/

namespace SemanticZoom.ChannelL0L3

/-! ### Concrete L0 Ring Buffer (with Explicit Mutable `tail`) & Gluing Function -/

/-- Concrete L0 circular ring-buffer state matching `examples/async_channel_l3.qme`
    (`head`, `tail`, `count`, `cap`, `buf`, `closed`). -/
structure RingL0 where
  buf    : List Nat
  cap    : Nat
  head   : Nat
  tail   : Nat
  count  : Nat
  closed : Bool
  deriving DecidableEq, Repr

/-- Explicit circular tail pointer invariant: `tail = (head + count) % cap`. -/
def RingL0.tail_eq (s : RingL0) : Prop :=
  s.tail = (s.head + s.count) % s.cap

/-- Well-formedness invariant of `RingL0`, including explicit circular `tail_eq`. -/
def RingL0.wf (s : RingL0) : Prop :=
  0 < s.cap ∧
  s.count ≤ s.cap ∧
  s.buf.length = s.cap ∧
  s.head < s.cap ∧
  s.tail < s.cap ∧
  s.tail = (s.head + s.count) % s.cap

/-- Initial empty open ring buffer of capacity `cap`. -/
def RingL0.empty (cap : Nat) : RingL0 :=
  { buf := List.replicate cap 0, cap := cap, head := 0, tail := 0, count := 0, closed := false }

/-- Event-B gluing function extracting the `count` buffered elements in FIFO order
    starting at `head` modulo `cap`. -/
def gluingSeq (s : RingL0) : List Nat :=
  (List.range s.count).map (fun i => s.buf.getD ((s.head + i) % s.cap) 0)

/-- Outcome of a bounded channel send, preserving `v` when full or closed
    so linear `once` payloads are never dropped (`ADR-013`). -/
inductive SendOutcome where
  | ok
  | full (v : Nat)
  | closedVal (v : Nat)
  deriving DecidableEq, Repr

/-- Concrete L0 push into circular ring buffer using explicit mutable `tail`:
    writes `s.tail % s.cap` and advances `tail := (s.tail + 1) % s.cap`
    (matching `examples/async_channel_l3.qme` lines 199-201). -/
def sendL0 (s : RingL0) (v : Nat) : RingL0 :=
  if !s.closed && s.count < s.cap then
    let slot := s.tail % s.cap
    let nextTail := (s.tail + 1) % s.cap
    { s with buf := s.buf.set slot v, tail := nextTail, count := s.count + 1 }
  else
    s

/-- Concrete L0 push returning both updated ring state and `SendOutcome`. -/
def sendL0Res (s : RingL0) (v : Nat) : RingL0 × SendOutcome :=
  if s.closed then
    (s, .closedVal v)
  else if s.count < s.cap then
    (sendL0 s v, .ok)
  else
    (s, .full v)

/-- Concrete L0 pop from circular ring buffer at `head`, advancing `(head + 1) % cap`
    while keeping `tail` invariant. -/
def recvL0 (s : RingL0) : RingL0 × Option Nat :=
  if 0 < s.count then
    let slot := s.head % s.cap
    let v := s.buf.getD slot 0
    let nextHead := (s.head + 1) % s.cap
    ({ s with head := nextHead, count := s.count - 1 }, some v)
  else
    (s, none)

/-- Concrete L0 sender-side close (marks closed, preserves buffered items and `tail` for receiver). -/
def closeTxL0 (s : RingL0) : RingL0 :=
  { s with closed := true }

/-- Iterative circular-buffer FIFO drain helper for `closeRxL0`. -/
def drainLoop (buf : List Nat) (cap head : Nat) : Nat → List Nat
  | 0     => []
  | n + 1 => buf.getD head 0 :: drainLoop buf cap ((head + 1) % cap) n

/-- Concrete L0 receiver-side close: marks closed, resets `head = 0`, `tail = 0`, `count = 0`
    (matching `examples/async_channel_l3.qme` lines 402-406), and drains all remaining
    buffered elements in strict FIFO order (`ADR-013`). -/
def closeRxL0 (s : RingL0) : RingL0 × List Nat :=
  ({ s with head := 0, tail := 0, count := 0, closed := true }, drainLoop s.buf s.cap s.head s.count)

/-! ### Abstract L3 Functional Specification (`specs/async_channel_l3.md`) -/

/-- Abstract L3 pure functional channel over `List Nat` (`Seq<T>`). -/
structure ChannelL3 where
  seq    : List Nat
  cap    : Nat
  closed : Bool
  deriving DecidableEq, Repr

/-- Abstract L3 invariant (`0 < cap ∧ seq.length ≤ cap`). -/
def ChannelL3.wf (a : ChannelL3) : Prop :=
  0 < a.cap ∧ a.seq.length ≤ a.cap

/-- Event-B gluing projection from `L0` ring buffer to `L3` functional state. -/
def glueL0ToL3 (s : RingL0) : ChannelL3 :=
  { seq := gluingSeq s, cap := s.cap, closed := s.closed }

/-- Abstract L3 send operation (`specs/async_channel_l3.md`). -/
def sendL3 (a : ChannelL3) (v : Nat) : ChannelL3 × SendOutcome :=
  if a.closed then
    (a, .closedVal v)
  else if a.seq.length < a.cap then
    ({ a with seq := a.seq ++ [v] }, .ok)
  else
    (a, .full v)

/-- Abstract L3 recv operation (`specs/async_channel_l3.md`). -/
def recvL3 (a : ChannelL3) : ChannelL3 × Option Nat :=
  match a.seq with
  | []      => (a, none)
  | x :: xs => ({ a with seq := xs }, some x)

/-- Abstract L3 sender close (`specs/async_channel_l3.md`). -/
def closeTxL3 (a : ChannelL3) : ChannelL3 :=
  { a with closed := true }

/-- Abstract L3 receiver close draining all buffered elements (`specs/async_channel_l3.md`). -/
def closeRxL3 (a : ChannelL3) : ChannelL3 × List Nat :=
  ({ a with seq := [], closed := true }, a.seq)

/-! ### Modular Arithmetic & List Index Helper Lemmas -/

private theorem getD_set_eq {α : Type} (xs : List α) (i : Nat) (v d : α) (hi : i < xs.length) :
    (xs.set i v).getD i d = v := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x tl ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.set_cons_succ, List.getD_cons_succ]
      exact ih k (Nat.lt_of_succ_lt_succ hi)

private theorem getD_set_ne {α : Type} (xs : List α) (i j : Nat) (v d : α) (hne : j ≠ i) :
    (xs.set i v).getD j d = xs.getD j d := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x tl ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ k => rfl
    | succ m =>
      cases j with
      | zero => rfl
      | succ k =>
        simp only [List.set_cons_succ, List.getD_cons_succ]
        exact ih m k (fun h => hne (congrArg Nat.succ h))

private theorem mod_add_ne_of_lt {cap head i count : Nat}
    (hHead : head < cap) (hi : i < count) (hCount : count < cap) :
    (head + i) % cap ≠ (head + count) % cap := by
  have h1 : head + i < cap ∨ (cap ≤ head + i ∧ head + i < 2 * cap) := by omega
  have h2 : head + count < cap ∨ (cap ≤ head + count ∧ head + count < 2 * cap) := by omega
  rcases h1 with ha | ⟨ha1, ha2⟩
  · rcases h2 with hb | ⟨hb1, hb2⟩
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
      omega
    · have hbMod : (head + count) % cap = head + count - cap := by
        rw [Nat.mod_eq_sub_mod hb1, Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt ha, hbMod]
      omega
  · rcases h2 with hb | ⟨hb1, hb2⟩
    · omega
    · have haMod : (head + i) % cap = head + i - cap := by
        rw [Nat.mod_eq_sub_mod ha1, Nat.mod_eq_of_lt (by omega)]
      have hbMod : (head + count) % cap = head + count - cap := by
        rw [Nat.mod_eq_sub_mod hb1, Nat.mod_eq_of_lt (by omega)]
      rw [haMod, hbMod]
      omega

private theorem mod_nextHead_shift (cap head i : Nat) :
    ((head + 1) % cap + i) % cap = (head + (i + 1)) % cap := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 i]

private theorem mod_tail_succ (head count cap : Nat) :
    ((head + count) % cap + 1) % cap = (head + (count + 1)) % cap := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private theorem mod_head_succ_count_pred {head count cap : Nat} (hPos : 0 < count) :
    ((head + 1) % cap + (count - 1)) % cap = (head + count) % cap := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  congr 1
  omega

private theorem drainLoop_eq_range_map (buf : List Nat) (cap : Nat) (hCap : 0 < cap) :
    ∀ (n head : Nat), head < cap →
      drainLoop buf cap head n = (List.range n).map (fun i => buf.getD ((head + i) % cap) 0)
  | 0, _, _ => rfl
  | n + 1, head, hHead => by
    unfold drainLoop
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hZero : (head + 0) % cap = head := by
      rw [Nat.add_zero, Nat.mod_eq_of_lt hHead]
    rw [hZero]
    congr 1
    have hNextLt : (head + 1) % cap < cap := Nat.mod_lt _ hCap
    rw [drainLoop_eq_range_map buf cap hCap n ((head + 1) % cap) hNextLt]
    refine List.map_congr_left ?_
    intro i _
    simp only [Function.comp_apply]
    rw [mod_nextHead_shift]

/-! ### Headline M3 Refinement & `tail_eq` Preservation Theorems (`L0 ⊑ L3`) -/

/-- Any well-formed `RingL0` satisfies the circular tail invariant `tail = (head + count) % cap`. -/
theorem ring_l0_tail_eq {s : RingL0} (hwf : s.wf) : s.tail_eq :=
  hwf.2.2.2.2.2

/-- Empty ring buffer satisfies `RingL0.wf` (including `tail_eq`) whenever `0 < cap`. -/
theorem ring_l0_empty_wf {cap : Nat} (hCap : 0 < cap) :
    (RingL0.empty cap).wf := by
  refine ⟨hCap, Nat.zero_le cap, List.length_replicate, hCap, hCap, ?_⟩
  simp [RingL0.empty]

/-- Exact capacity bound: `(gluingSeq s).length = s.count` and `≤ s.cap`. -/
theorem ring_l0_capacity_bound {s : RingL0} (hwf : s.wf) :
    (gluingSeq s).length = s.count ∧ (gluingSeq s).length ≤ s.cap := by
  have hLen : (gluingSeq s).length = s.count := by
    simp [gluingSeq]
  exact ⟨hLen, hLen ▸ hwf.2.1⟩

/-- Gluing projection always produces a well-formed `ChannelL3`. -/
theorem ring_l0_glue_wf {s : RingL0} (hwf : s.wf) :
    (glueL0ToL3 s).wf := by
  exact ⟨hwf.1, (ring_l0_capacity_bound hwf).2⟩

/-- `sendL0` preserves `RingL0.wf`, including `tail < cap` and `tail = (head + count) % cap`. -/
theorem ring_l0_send_wf {s : RingL0} {v : Nat} (hwf : s.wf) :
    (sendL0 s v).wf := by
  rcases hwf with ⟨hCap, hCount, hBufLen, hHead, hTail, hTailEq⟩
  unfold sendL0
  split
  · rename_i hCond
    have hLt : s.count < s.cap := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      exact hCond.2
    refine ⟨hCap, Nat.succ_le_of_lt hLt, ?_, hHead, Nat.mod_lt _ hCap, ?_⟩
    · simp [hBufLen]
    · simp only
      rw [hTailEq, mod_tail_succ]
  · exact ⟨hCap, hCount, hBufLen, hHead, hTail, hTailEq⟩

/-- Explicit theorem: `sendL0` preserves the circular invariant `tail = (head + count) % cap`. -/
theorem ring_l0_send_preserves_tail_eq {s : RingL0} {v : Nat} (hwf : s.wf) :
    (sendL0 s v).tail_eq :=
  (ring_l0_send_wf hwf).2.2.2.2.2

/-- Exact FIFO append refinement across circular wrap-around using explicit mutable `tail`:
    when open with available capacity, `gluingSeq (sendL0 s v) = gluingSeq s ++ [v]`
    and `glueL0ToL3 (sendL0 s v) = (sendL3 (glueL0ToL3 s) v).1`. -/
theorem ring_l0_send_refines_l3 {s : RingL0} {v : Nat}
    (hwf : s.wf) (hOpen : s.closed = false) (hLt : s.count < s.cap) :
    gluingSeq (sendL0 s v) = gluingSeq s ++ [v] ∧
    glueL0ToL3 (sendL0 s v) = (sendL3 (glueL0ToL3 s) v).1 := by
  rcases hwf with ⟨hCap, _, hBufLen, hHead, hTail, hTailEq⟩
  have hSlotEq : s.tail % s.cap = (s.head + s.count) % s.cap := by
    rw [Nat.mod_eq_of_lt hTail, hTailEq]
  have hSendEq :
      sendL0 s v =
        { s with
          buf := s.buf.set ((s.head + s.count) % s.cap) v,
          tail := (s.tail + 1) % s.cap,
          count := s.count + 1 } := by
    simp [sendL0, hOpen, hLt, hSlotEq]
  have hTailLt : (s.head + s.count) % s.cap < s.buf.length := by
    rw [hBufLen]
    exact Nat.mod_lt _ hCap
  have hSeq : gluingSeq (sendL0 s v) = gluingSeq s ++ [v] := by
    rw [hSendEq]
    unfold gluingSeq
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    congr 1
    · refine List.map_congr_left ?_
      intro i hi
      have hiLt : i < s.count := List.mem_range.mp hi
      have hNe : (s.head + i) % s.cap ≠ (s.head + s.count) % s.cap :=
        mod_add_ne_of_lt hHead hiLt hLt
      exact getD_set_ne s.buf ((s.head + s.count) % s.cap) ((s.head + i) % s.cap) v 0 hNe
    · simp only [getD_set_eq s.buf ((s.head + s.count) % s.cap) v 0 hTailLt]
  have hLenLt : (gluingSeq s).length < s.cap := by
    simpa [gluingSeq] using hLt
  have hGlue : glueL0ToL3 (sendL0 s v) = (sendL3 (glueL0ToL3 s) v).1 := by
    simp only [glueL0ToL3, sendL3, hOpen, Bool.false_eq_true, ↓reduceIte, hLenLt, hSeq]
    rw [hSendEq]
    simp [hOpen]
  exact ⟨hSeq, hGlue⟩

/-- Total simulation of `sendL0Res` against `sendL3` covering open, full, and closed states. -/
theorem ring_l0_send_res_refines_l3 {s : RingL0} {v : Nat} (hwf : s.wf) :
    (glueL0ToL3 (sendL0Res s v).1, (sendL0Res s v).2) = sendL3 (glueL0ToL3 s) v := by
  cases hCl : s.closed with
  | true =>
    simp [sendL0Res, sendL3, glueL0ToL3, hCl]
  | false =>
    by_cases hLt : s.count < s.cap
    · have hLenLt : (gluingSeq s).length < s.cap := by simpa [gluingSeq] using hLt
      have ⟨hSeq, _⟩ := ring_l0_send_refines_l3 (v := v) hwf hCl hLt
      have hSendClosed : (sendL0 s v).closed = false := by
        simp [sendL0, hCl, hLt]
      have hSendCap : (sendL0 s v).cap = s.cap := by
        simp [sendL0, hCl, hLt]
      simp only [sendL0Res, sendL3, glueL0ToL3, hCl, Bool.false_eq_true, ↓reduceIte, hLt, hLenLt,
        hSeq, hSendClosed, hSendCap]
    · have hNotLenLt : ¬ (gluingSeq s).length < s.cap := by simpa [gluingSeq] using hLt
      simp [sendL0Res, sendL3, glueL0ToL3, hCl, hLt, hNotLenLt]

/-- `recvL0` preserves `RingL0.wf`, including `tail = (head + count) % cap`. -/
theorem ring_l0_recv_wf {s : RingL0} (hwf : s.wf) :
    (recvL0 s).1.wf := by
  rcases hwf with ⟨hCap, hCount, hBufLen, hHead, hTail, hTailEq⟩
  unfold recvL0
  split
  · rename_i hPos
    refine ⟨hCap, Nat.le_trans (Nat.sub_le _ _) hCount, hBufLen, Nat.mod_lt _ hCap, hTail, ?_⟩
    simp only
    rw [hTailEq, mod_head_succ_count_pred hPos]
  · exact ⟨hCap, hCount, hBufLen, hHead, hTail, hTailEq⟩

/-- Explicit theorem: `recvL0` preserves the circular invariant `tail = (head + count) % cap`. -/
theorem ring_l0_recv_preserves_tail_eq {s : RingL0} (hwf : s.wf) :
    (recvL0 s).1.tail_eq :=
  (ring_l0_recv_wf hwf).2.2.2.2.2

/-- Exact FIFO pop refinement across circular wrap-around:
    when non-empty (`0 < s.count`), `recvL0 s` returns `(gluingSeq s).head?`,
    updates `gluingSeq` to `(gluingSeq s).tail`, and simulates `recvL3`. -/
theorem ring_l0_recv_refines_l3 {s : RingL0}
    (hwf : s.wf) (hPos : 0 < s.count) :
    (recvL0 s).2 = (gluingSeq s).head? ∧
    gluingSeq (recvL0 s).1 = (gluingSeq s).tail ∧
    (glueL0ToL3 (recvL0 s).1, (recvL0 s).2) = recvL3 (glueL0ToL3 s) := by
  rcases hwf with ⟨hCap, _, _, hHead, _, _⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hPos)
  have hHeadMod : s.head % s.cap = s.head := Nat.mod_eq_of_lt hHead
  have hRecvEq :
      recvL0 s =
        ({ s with head := (s.head + 1) % s.cap, count := m }, some (s.buf.getD s.head 0)) := by
    simp [recvL0, hm, hHeadMod]
  have hHeadZero : (s.head + 0) % s.cap = s.head := by
    rw [Nat.add_zero, hHeadMod]
  have hGluingCons :
      gluingSeq s =
        s.buf.getD s.head 0 ::
          (List.range m).map (fun i => s.buf.getD ((s.head + (i + 1)) % s.cap) 0) := by
    unfold gluingSeq
    rw [hm, List.range_succ_eq_map, List.map_cons, List.map_map, hHeadZero]
    rfl
  have hHeadEq : (recvL0 s).2 = (gluingSeq s).head? := by
    rw [hRecvEq, hGluingCons]
    rfl
  have hTailEq : gluingSeq (recvL0 s).1 = (gluingSeq s).tail := by
    rw [hRecvEq, hGluingCons]
    simp only [gluingSeq, List.tail_cons]
    refine List.map_congr_left ?_
    intro i _
    rw [mod_nextHead_shift]
  have hSim : (glueL0ToL3 (recvL0 s).1, (recvL0 s).2) = recvL3 (glueL0ToL3 s) := by
    simp only [glueL0ToL3, recvL3]
    rw [hTailEq, hGluingCons, hRecvEq]
    simp
  exact ⟨hHeadEq, hTailEq, hSim⟩

/-- Total simulation of `recvL0` against `recvL3` covering both empty and non-empty states. -/
theorem ring_l0_recv_total_refines_l3 {s : RingL0} (hwf : s.wf) :
    (glueL0ToL3 (recvL0 s).1, (recvL0 s).2) = recvL3 (glueL0ToL3 s) := by
  by_cases hPos : 0 < s.count
  · exact (ring_l0_recv_refines_l3 hwf hPos).2.2
  · have hZero : s.count = 0 := by omega
    simp [recvL0, recvL3, glueL0ToL3, gluingSeq, hZero]

/-- Sender-side close preserves `RingL0.wf` (including `tail_eq`) and refines `closeTxL3`. -/
theorem ring_l0_close_tx_refines_l3 {s : RingL0} (hwf : s.wf) :
    (closeTxL0 s).wf ∧ glueL0ToL3 (closeTxL0 s) = closeTxL3 (glueL0ToL3 s) := by
  refine ⟨hwf, ?_⟩
  rfl

/-- Explicit theorem: `closeTxL0` preserves the circular invariant `tail = (head + count) % cap`. -/
theorem ring_l0_close_tx_preserves_tail_eq {s : RingL0} (hwf : s.wf) :
    (closeTxL0 s).tail_eq :=
  (ring_l0_close_tx_refines_l3 hwf).1.2.2.2.2.2

/-- Receiver-side close (`closeRxL0`) sets `closed = true`, resets `head = tail = count = 0`,
    preserves `wf` (including `tail_eq`), drains the exact `gluingSeq s` in FIFO order
    (zero `once` payload loss), and simulates `closeRxL3`. -/
theorem ring_l0_close_rx_drains_exact {s : RingL0} (hwf : s.wf) :
    (closeRxL0 s).1.closed = true ∧
    (closeRxL0 s).1.count = 0 ∧
    (closeRxL0 s).1.wf ∧
    (closeRxL0 s).2 = gluingSeq s ∧
    (glueL0ToL3 (closeRxL0 s).1, (closeRxL0 s).2) = closeRxL3 (glueL0ToL3 s) := by
  rcases hwf with ⟨hCap, _, hBufLen, hHead, _, _⟩
  have hDrain : drainLoop s.buf s.cap s.head s.count = gluingSeq s :=
    drainLoop_eq_range_map s.buf s.cap hCap s.count s.head hHead
  have hWfClosed : (closeRxL0 s).1.wf := by
    refine ⟨hCap, Nat.zero_le s.cap, hBufLen, hCap, hCap, ?_⟩
    simp [closeRxL0]
  refine ⟨rfl, rfl, hWfClosed, hDrain, ?_⟩
  simp [closeRxL0, closeRxL3, glueL0ToL3, gluingSeq, hDrain]

/-- Explicit theorem: `closeRxL0` preserves the circular invariant `tail = (head + count) % cap`. -/
theorem ring_l0_close_rx_preserves_tail_eq {s : RingL0} (hwf : s.wf) :
    (closeRxL0 s).1.tail_eq :=
  (ring_l0_close_rx_drains_exact hwf).2.2.1.2.2.2.2.2

end SemanticZoom.ChannelL0L3
