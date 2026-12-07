import ProvableZdr.Gate.Proof.Sub.Kept.Row
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainMonitor
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude

/-! The reply plaintext along a "kept since" row.

`Plain h s` is the reply-plaintext statement at any state: the session waits to send the seal of the bytes
in the record buffer. `Row.plain_of_since` carries it from the anchor step of a row to every
live position of the row, for a row that keeps the record's bytes and whose SYSCALL positions
complete no call that moves a waiting session. This file imports the row definitions of the
"kept since" engine (`Sub/Kept/Row.lean`) and none of its proofs. -/
namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUser.Machine
open ProvableZdr.Gate.Proof.Sub.Kept

/-- The record buffer at 0x5510f1 holds `m` (0x3621 bytes, `frameSize`). -/
def Rec (s : KernelState) (m : ByteArray) : Prop :=
  ∀ k, k < 0x3621 → Control.gateByte s (0x5510f1 + k) = m.data[k]?

/-- The reply plaintext at one state: the session waits to send the seal of the bytes in the record buffer. -/
def Plain (h : List Edge) (s : KernelState) : Prop :=
  ∃ keys i r f m, W keys i r f (monAt installed h) ∧ sealRep keys i m = some f ∧ Rec s m

theorem Rec.of_bytes {s u : KernelState} {m : ByteArray} (rec : Rec u m)
    (same : ∀ k, k < 0x3621 → Control.gateByte s (0x5510f1 + k) = Control.gateByte u (0x5510f1 + k)) :
    Rec s m := fun k hk => (same k hk).trans (rec k hk)

/-- Every edge of a reached history is a step of the engine. -/
theorem reached_edge {m : Model} {h : List Edge} {s : KernelState} (r : Reached m h s) :
    ∀ e ∈ h, Engine.step P e.before e.decision = .next e.after e.events := by
  induction r with
  | boot => intro e mem; cases mem
  | snoc prior step ih =>
    intro e mem
    rcases List.mem_append.mp mem with old | new
    · exact ih e old
    · cases List.mem_singleton.mp new
      exact step

/-- The measured SYSCALL sites lie in the reached gate text. -/
theorem rows_reached : ∀ p ∈ Coverage.syscallRows, ReleasePC.reached p.1 = true := by decide +kernel

theorem row_reached {pc nr : Nat} (row : (pc, nr) ∈ Coverage.syscallRows) : ReleasePC.reached pc = true :=
  rows_reached (pc, nr) row

/-- A completed PID-1 call is the pending or blocked call PID 1 holds at the source. -/
theorem call_saved {e : Edge} {c : Call} (call : e.call = some c) (parent : c.tid = pid1) :
    ∃ task entry, e.before.external.task? pid1 = some task ∧
      (task.phase = .syscall entry ∨ ∃ wait, task.phase = .blocked entry wait) ∧
      c.nr = (Engine.syscallNumber entry.context).toNat := by
  cases dec : e.decision with
  | reply a =>
    obtain ⟨ref, _, num, _, _⟩ := Contracts.Attempt.call_reply dec call
    obtain ⟨found, ph, _⟩ := Contracts.Attempt.ref_task ref
    exact ⟨ref.task, ref.entry, parent ▸ found, .inl ph, num⟩
  | resume tid a =>
    obtain ⟨who, t, entry, wait, found, ph, num, _, _⟩ := Contracts.Attempt.call_resume dec call
    exact ⟨t, entry, (who.symm.trans parent) ▸ found, .inr ⟨wait, ph⟩, num⟩
  | _ => simp [Edge.call, dec] at call

/-- A completed PID-1 call was issued at a SYSCALL of the measured table, with its number; PID 1's
saved issue context is at that SYSCALL. -/
theorem call_site (machine : Receive.ReachedMachineInv) {h : List Edge} {w : Cursor} {e : Edge} {c : Call}
    (inv : Invariant installed h e.before w) (call : e.call = some c) (parent : c.tid = pid1) :
    ∃ ctx, Here e.before ctx ∧ (ctx.RIP.toNat, c.nr) ∈ Coverage.syscallRows := by
  have mi := machine inv
  obtain ⟨task, entry, found, ph, num⟩ := call_saved call parent
  have measured : Coverage.MeasuredEntry entry := by
    rcases ph with pending | ⟨wait, blocked⟩
    · exact mi.pid1Ctx.pending found pending
    · exact mi.pid1Ctx.blocked found blocked
  obtain ⟨pc, ret, registers, _⟩ := measured
  refine ⟨Pid1Prov.savedIssueContext entry, .inr ⟨task, entry, found, ?_, rfl⟩, ?_⟩
  · rcases ph with pending | ⟨wait, blocked⟩
    · exact .inl pending
    · exact .inr (.inl ⟨wait, blocked⟩)
  · have ip : (Pid1Prov.savedIssueContext entry).RIP = pc := by
      change BitVec.sub entry.returnPoint.rip 2 = pc
      rw [ret]
      exact BitVec.add_sub_cancel pc 2
    rw [ip, num]
    exact registers.row

/-- One more edge on which PID 1 completes no moving call. -/
theorem waiting_one {keys : Keys} {i r : Nat} {f : Frame} {h : List Edge} {e : Edge}
    (wm : W keys i r f (monAt installed h))
    (quiet : ∀ c, e.call = some c → c.tid = pid1 → Quiet c.nr) : W keys i r f (monAt installed (h ++ [e])) :=
  waiting_along [e] h wm fun x mem => by
    cases List.mem_singleton.mp mem
    exact quiet

/-- PID 1's own instruction completes no call. -/
theorem waiting_run {keys : Keys} {i r : Nat} {f : Frame} {h : List Edge} {s u : KernelState}
    {inputs : StepInputs} {es : List Event} (wm : W keys i r f (monAt installed h)) :
    W keys i r f (monAt installed (h ++ [⟨s, .run inputs, u, es⟩])) :=
  waiting_one wm fun c call _ => by simp [Edge.call] at call

/-- PID 1 is at no `kill` CALL while the session waits to send a reply: the main proof's kill cut
names an attempt that may still be killed, and a waiting attempt with a child was killed. -/
theorem no_kill_while_waiting {keys : Keys} {i r : Nat} {f : Frame} {h : List Edge} {s : KernelState}
    {w : Cursor} (inv : Invariant installed h s w) (wm : W keys i r f (monAt installed h))
    (sel : Control.selected s) (pc : s.RIP.toNat ∈ ReleasePC.killCalls) : False := by
  obtain ⟨j, q, tid, act, found, elig, child, _⟩ := inv.endpoint.refined.kill.call ⟨sel.1, sel.2⟩ pc
  obtain ⟨q', found', ok⟩ := (Contracts.Attempt.monitor_inv installed (history h)).active j act
  cases Option.some.inj (found.symm.trans found')
  have ph : (monAt installed h).session.phase = .waitingToReply keys i r f := wm
  rw [ph] at ok
  simp only [Contracts.Attempt.PhaseOk] at ok
  have full := ok.2.2.1 (by rw [child]; rfl)
  obtain ⟨_, _, _, _, _, _, killed⟩ := full
  rcases killed with k | k <;> rw [elig.1] at k <;> cases k

/-- No SYSCALL in these spans is `read`, `open`, `wait4`, `kill` or `clock_nanosleep`. -/
def quietSpans (l : List Span) : Bool :=
  l.all fun p => Coverage.syscallRows.all fun q =>
    !(decide (p.lo ≤ q.1) && decide (q.1 ≤ p.hi)) ||
      !(q.2 == 0 || q.2 == 2 || q.2 == 61 || q.2 == 62 || q.2 == 230)

theorem quietSpans_sound {l : List Span} (ok : quietSpans l = true) {p : Span} (mem : p ∈ l)
    {pc nr : Nat} (lo : p.lo ≤ pc) (hi : pc ≤ p.hi) (row : (pc, nr) ∈ Coverage.syscallRows) : Quiet nr := by
  have one := List.all_eq_true.mp (List.all_eq_true.mp ok p mem) (pc, nr) row
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at one
  rcases one with (no | no) | quiet
  · exact (no lo).elim
  · exact (no hi).elim
  · exact ⟨quiet.1.1.1.1, quiet.1.1.1.2, quiet.1.1.2, quiet.1.2, quiet.2⟩

theorem getElem?_mid {α : Type} (a : List α) (x : α) (b : List α) : (a ++ x :: b)[a.length]? = some x := by
  simp

/-- The anchor step of a row with no crypto-return anchor is PID 1's instruction at an anchor
position. -/
theorem anchored_plain {r : Row} (plain : r.returns = []) {h0 : List Edge} {e0 : Edge}
    (anchored : r.Anchored h0 e0) : ∃ p ∈ r.anchors, onSpan h0 (ThreadContext.capture e0.before) p := by
  rcases anchored with ⟨_, on⟩ | ⟨p, mem, _⟩
  · exact on
  · rw [plain] at mem
    cases mem

/-- From the anchor step of a row to a live position: the session keeps the sealed frame, and the
record keeps its bytes. -/
theorem plain_of_since (machine : Receive.ReachedMachineInv) {r : Row} (plain : r.returns = [])
    (bytes : ∀ k, k < 0x3621 → r.Q (0x5510f1 + k))
    (quiet : quietSpans (r.live ++ r.anchors) = true)
    (entry : ∀ {h0 : List Edge} {e0 : Edge} {w0 : Cursor} {i : StepInputs}, Invariant installed h0 e0.before w0 →
      Control.selected e0.before → (∃ p ∈ r.anchors, onSpan h0 (ThreadContext.capture e0.before) p) →
      Engine.step P e0.before (.run i) = .next e0.after e0.events → Plain h0 e0.after)
    {h : List Edge} {s : KernelState} {w : Cursor} {val : X86.Syntax.Reg → BitVec 64}
    (inv : Invariant installed h s w) (since : r.Since h s val) : Plain h s := by
  obtain ⟨h0, e0, w0, rest, i0, split, inv0, run0, sel0, anchored, _, same, stay, _⟩ := since
  have anchor := anchored_plain plain anchored
  have step0 : Engine.step P e0.before (.run i0) = .next e0.after e0.events := by
    have one := reached_edge inv.reached e0 (by rw [split]; simp)
    rwa [run0] at one
  obtain ⟨keys, i, r', f, m, wm, sealed, rec⟩ := entry inv0 sel0 anchor step0
  refine ⟨keys, i, r', f, m, ?_, sealed, ?_⟩
  · rw [split]
    apply waiting_along (e0 :: rest) h0 wm
    intro x mem c call parent
    rcases List.mem_cons.mp mem with first | later
    · subst first
      simp [Edge.call, run0] at call
    · obtain ⟨pre, post, cut⟩ := List.append_of_mem later
      have whole : h = (h0 ++ e0 :: pre) ++ x :: post := by rw [split, cut]; simp
      obtain ⟨wx, invx⟩ := inv.prefix (h0 ++ e0 :: pre).length x (by rw [whole]; exact getElem?_mid _ _ _)
      have prior : Invariant installed (h0 ++ e0 :: pre) x.before wx := by
        rw [whole, List.take_left] at invx
        exact invx
      obtain ⟨ctx, here, row⟩ := call_site machine prior call parent
      obtain ⟨p, listed, lo, hi, _⟩ := stay pre x post cut ctx here (row_reached row)
      exact quietSpans_sound quiet listed lo hi row
  · intro k hk
    exact (same (0x5510f1 + k) (bytes k hk)).trans (rec k hk)

/-- The same at a live position where PID 1 runs. -/
theorem plain_of_holds (machine : Receive.ReachedMachineInv) {r : Row} (plain : r.returns = [])
    (bytes : ∀ k, k < 0x3621 → r.Q (0x5510f1 + k))
    (quiet : quietSpans (r.live ++ r.anchors) = true)
    (entry : ∀ {h0 : List Edge} {e0 : Edge} {w0 : Cursor} {i : StepInputs}, Invariant installed h0 e0.before w0 →
      Control.selected e0.before → (∃ p ∈ r.anchors, onSpan h0 (ThreadContext.capture e0.before) p) →
      Engine.step P e0.before (.run i) = .next e0.after e0.events → Plain h0 e0.after)
    {h : List Edge} {s : KernelState} {w : Cursor} (inv : Invariant installed h s w) (holds : r.Holds h s)
    (sel : Control.selected s) (on : ∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p) : Plain h s :=
  plain_of_since machine plain bytes quiet entry inv (holds _ (.inl (Control.activeContext sel.1 sel.2)) on)

/-! ### The record alone -/

/-- The record's bytes: 0x3621 bytes at 0x5510f1. -/
def recordBytes : List (Nat × Nat) := [(0x5510f1, 0x554712)]

theorem record_Q (k : Nat) (hk : k < 0x3621) : ∃ p ∈ recordBytes, p.1 ≤ 0x5510f1 + k ∧ 0x5510f1 + k < p.2 :=
  ⟨(0x5510f1, 0x554712), List.mem_singleton.mpr rfl, by omega, by omega⟩

/-- The hypothesis form of a row. -/
def RowHolds (r : Row) : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w → r.Holds h s

/-- PID 1's step at `pc` ends with the reply plaintext in the record, and the session waits to send
its seal. -/
def Entry (pc : Nat) : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState} {es : List Event},
    Invariant installed h s w → Control.selected s → s.RIP.toNat = pc →
    Engine.step P s (.run i) = .next u es → Plain h u

/-- An instruction that writes no memory keeps the record. -/
theorem Rec.unwritten {pc : BitVec 64} (spec : WriteCensus.WriteSpec pc .none) {h : List Edge} {s : KernelState}
    {w : Cursor} {i : StepInputs} {u : KernelState} {es : List Event} {m : ByteArray}
    (inv : Invariant installed h s w) (on : Control.selected s) (ip : s.RIP = pc)
    (run : Engine.step P s (.run i) = .next u es) (rec : Rec s m) : Rec u m :=
  fun k hk => ((spec inv on ip run).1 _ (fun write => write)).trans (rec k hk)

/-- The last edge of a reached history: its source is reached, and its target is the state. -/
theorem reached_last {m : Model} {pre : List Edge} {e : Edge} {s : KernelState}
    (r : Reached m (pre ++ [e]) s) : Reached m pre e.before ∧ s = e.after := by
  generalize split : pre ++ [e] = hist at r
  cases r with
  | boot => simp at split
  | snoc prior _ =>
    have prev := List.append_inj_left' split rfl
    have edge := Option.some.inj (by simpa using congrArg List.getLast? split)
    cases prev
    cases edge
    exact ⟨prior, rfl⟩

/-- Every prefix of a reached history that ends with an edge is reached, at that edge's target. -/
theorem reached_take {m : Model} {h : List Edge} {s : KernelState} (r : Reached m h s) :
    ∀ (a : List Edge) (e : Edge) (b : List Edge), h = a ++ e :: b → Reached m (a ++ [e]) e.after := by
  induction r with
  | boot => intro a e b split; simp at split
  | @snoc h' s' d u es prior step ih =>
    intro a e b split
    rcases List.eq_nil_or_concat b with rfl | ⟨b', y, rfl⟩
    · have prev := List.append_inj_left' split rfl
      have edge := Option.some.inj (by simpa using congrArg List.getLast? split)
      cases prev
      cases edge
      exact .snoc prior step
    · have whole : h' ++ [⟨s', d, u, es⟩] = (a ++ e :: b') ++ [y] := by rw [split]; simp
      exact ih a e b' (List.append_inj_left' whole rfl)

/-- The anchor step of a "since" fact, with the invariant on both sides of it, and the bytes the
row keeps from it. -/
theorem since_anchor {r : Row} (plain : r.returns = []) {h : List Edge} {s : KernelState} {w : Cursor}
    {val : X86.Syntax.Reg → BitVec 64} (inv : Invariant installed h s w) (since : r.Since h s val) :
    ∃ (h0 : List Edge) (s0 u0 : KernelState) (i0 : StepInputs) (es0 : List Event) (w0 w1 : Cursor),
      Invariant installed h0 s0 w0 ∧ Control.selected s0 ∧
      (∃ p ∈ r.anchors, onSpan h0 (ThreadContext.capture s0) p) ∧
      Engine.step P s0 (.run i0) = .next u0 es0 ∧
      Invariant installed (h0 ++ [⟨s0, .run i0, u0, es0⟩]) u0 w1 ∧
      (∀ a, r.Q a → Control.gateByte s a = Control.gateByte u0 a) := by
  obtain ⟨h0, e0, w0, rest, i0, split, inv0, run0, sel0, anchored, _, same, _, _⟩ := since
  have anchor := anchored_plain plain anchored
  obtain ⟨s0, d0, u0, es0⟩ := e0
  cases (show d0 = .run i0 from run0)
  have step0 : Engine.step P s0 (.run i0) = .next u0 es0 :=
    reached_edge inv.reached ⟨s0, .run i0, u0, es0⟩ (by rw [split]; simp)
  refine ⟨h0, s0, u0, i0, es0, w0, ?_⟩
  suffices after : ∃ w1, Invariant installed (h0 ++ [⟨s0, .run i0, u0, es0⟩]) u0 w1 by
    obtain ⟨w1, inv1⟩ := after
    exact ⟨w1, inv0, sel0, anchor, step0, inv1, same⟩
  cases rest with
  | nil =>
    subst split
    obtain ⟨_, rfl⟩ := reached_last inv.reached
    exact ⟨w, inv⟩
  | cons x post =>
    have whole : h = (h0 ++ [Edge.mk s0 (.run i0) u0 es0]) ++ x :: post := by rw [split]; simp
    obtain ⟨wx, invx⟩ := inv.prefix (h0 ++ [Edge.mk s0 (.run i0) u0 es0]).length x
      (by rw [whole]; exact getElem?_mid _ _ _)
    rw [whole, List.take_left] at invx
    have adjacent : x.before = u0 :=
      (reached_last (reached_last (reached_take inv.reached _ x post whole)).1).2
    rw [adjacent] at invx
    exact ⟨wx, invx⟩

/-- The invariant before and after an edge of an invariant history. -/
theorem inv_around {h : List Edge} {s : KernelState} {w : Cursor} (inv : Invariant installed h s w)
    {a : List Edge} {x : Edge} {b : List Edge} (split : h = a ++ x :: b) :
    (∃ w0, Invariant installed a x.before w0) ∧ ∃ w1, Invariant installed (a ++ [x]) x.after w1 := by
  constructor
  · obtain ⟨w0, inv0⟩ := inv.prefix a.length x (by rw [split]; exact getElem?_mid _ _ _)
    rw [split, List.take_left] at inv0
    exact ⟨w0, inv0⟩
  · cases b with
    | nil =>
      subst split
      obtain ⟨_, rfl⟩ := reached_last inv.reached
      exact ⟨w, inv⟩
    | cons y post =>
      have whole : h = (a ++ [x]) ++ y :: post := by rw [split]; simp
      obtain ⟨wy, invy⟩ := inv.prefix (a ++ [x]).length y (by rw [whole]; exact getElem?_mid _ _ _)
      rw [whole, List.take_left] at invy
      have adjacent : y.before = x.after :=
        (reached_last (reached_last (reached_take inv.reached _ y post whole)).1).2
      rw [adjacent] at invy
      exact ⟨wy, invy⟩

/-- A state property carried along the edges after `e` of an invariant history. -/
theorem carried_along {J : KernelState → Prop} : ∀ (rest pre : List Edge) (e : Edge) {s : KernelState}
    {w : Cursor}, Invariant installed (pre ++ e :: rest) s w → J e.after →
    (∀ a x b, rest = a ++ x :: b → ∀ w0 w1, Invariant installed (pre ++ e :: a) x.before w0 →
      Invariant installed ((pre ++ e :: a) ++ [x]) x.after w1 → J x.before → J x.after) → J s
  | [], pre, e, s, w, inv, start, _ => by
    obtain ⟨_, rfl⟩ := reached_last (pre := pre) (e := e) inv.reached
    exact start
  | x :: rest, pre, e, s, w, inv, start, step => by
    obtain ⟨⟨w0, inv0⟩, ⟨w1, inv1⟩⟩ := inv_around inv (a := pre ++ [e]) (x := x) (b := rest) (by simp)
    have adjacent : x.before = e.after := (reached_last inv0.reached).2
    have one : J x.after :=
      step [] x rest rfl w0 w1 (by simpa using inv0) (by simpa using inv1) (by rw [adjacent]; exact start)
    refine carried_along rest (pre ++ [e]) x (s := s) (w := w) (by simpa using inv) one ?_
    intro a y b cut w0' w1' i0 i1 j
    exact step (x :: a) y b (by rw [cut]; rfl) w0' w1' (by simpa using i0) (by simpa using i1) j

/-- A state property carried from the anchor step of a "since" fact to the state it speaks about:
the anchor step establishes it, and every later edge keeps it. For each later edge, PID 1 is on
the row before it. -/
theorem since_carried {r : Row} (plain : r.returns = []) {J : KernelState → Prop} {h : List Edge} {s : KernelState} {w : Cursor}
    {val : X86.Syntax.Reg → BitVec 64} (inv : Invariant installed h s w) (since : r.Since h s val)
    (start : ∀ {h0 : List Edge} {s0 u0 : KernelState} {i0 : StepInputs} {es0 : List Event} {w0 w1 : Cursor},
      Invariant installed h0 s0 w0 → Control.selected s0 →
      (∃ p ∈ r.anchors, onSpan h0 (ThreadContext.capture s0) p) →
      Engine.step P s0 (.run i0) = .next u0 es0 →
      Invariant installed (h0 ++ [⟨s0, .run i0, u0, es0⟩]) u0 w1 → J u0)
    (step : ∀ {h1 : List Edge} {x : Edge} {w0 w1 : Cursor}, Invariant installed h1 x.before w0 →
      Invariant installed (h1 ++ [x]) x.after w1 →
      (∀ ctx, Here x.before ctx → ReleasePC.reached ctx.RIP.toNat = true →
        ∃ p ∈ r.live ++ r.anchors, onSpan h1 ctx p) →
      J x.before → J x.after) : J s := by
  obtain ⟨h0, e0, w0, rest, i0, split, inv0, run0, sel0, anchored, _, _, stay, _⟩ := since
  have anchor := anchored_plain plain anchored
  obtain ⟨s0, d0, u0, es0⟩ := e0
  cases (show d0 = .run i0 from run0)
  have step0 : Engine.step P s0 (.run i0) = .next u0 es0 :=
    reached_edge inv.reached ⟨s0, .run i0, u0, es0⟩ (by rw [split]; simp)
  obtain ⟨_, ⟨w1, inv1⟩⟩ := inv_around inv split
  subst split
  refine carried_along rest h0 ⟨s0, .run i0, u0, es0⟩ inv (start inv0 sel0 anchor step0 inv1) ?_
  intro a x b cut wa wb ia ib j
  exact step ia ib (fun ctx here reached => stay a x b cut ctx here reached) j

/-- The record at a live position of a row that keeps it, from what the anchor step leaves. -/
theorem rec_of_holds {r : Row} (plain : r.returns = []) (bytes : ∀ k, k < 0x3621 → r.Q (0x5510f1 + k)) {m : ByteArray}
    (entry : ∀ {h0 : List Edge} {s0 u0 : KernelState} {i0 : StepInputs} {es0 : List Event} {w0 w1 : Cursor},
      Invariant installed h0 s0 w0 → Control.selected s0 →
      (∃ p ∈ r.anchors, onSpan h0 (ThreadContext.capture s0) p) →
      Engine.step P s0 (.run i0) = .next u0 es0 →
      Invariant installed (h0 ++ [⟨s0, .run i0, u0, es0⟩]) u0 w1 → Rec u0 m)
    {h : List Edge} {s : KernelState} {w : Cursor} (inv : Invariant installed h s w) (holds : r.Holds h s)
    (sel : Control.selected s) (on : ∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p) : Rec s m := by
  obtain ⟨h0, s0, u0, i0, es0, w0, w1, inv0, sel0, anchor, step0, inv1, same⟩ :=
    since_anchor plain inv (holds _ (.inl (Control.activeContext sel.1 sel.2)) on)
  exact (entry inv0 sel0 anchor step0 inv1).of_bytes fun k hk => same _ (bytes k hk)

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
