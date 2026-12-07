import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.FrameRelease
import ProvableZdr.Gate.Proof.Machine.Cut.CursorUnique
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.Kept.Edge
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseFold
import ProvableZdr.Gate.Proof.Sub.SealSite.CallSite

/-! # Carrying a record to a frame CALL

The stored-byte windows at the frame CALLs (`doc_window`, `ready_window`, `fail_window`) read the
record at an earlier point of PID 1's path, its record-return point, and carry it to the CALL. This
file is the shared carry, on source facts only (`Row.holds_src`).

* `row_quiet_src`: a row's anchor step and its stay complete no PID-1 call (`QuietEdge`) when no
  measured SYSCALL lies on its spans (`NoSyscall`).
* `row_not_done_src`: they complete no session write (`FrameRelease.Done`) when no measured
  `write` SYSCALL lies on its spans (`NoWrite`). A quiet edge is never `Done` (`not_done`).
* `raw_of_window`: at a frame CALL's arrival, a suffix of the history with no `Done` edge keeps the
  session stream (`FrameRelease.tail_release`, as in `rep_raw_src`). If the boot
  ingress edge lies inside the suffix, the stream is empty at both ends.
* `cursor_of_window`: the cursor is then the one at the start of the suffix
  (`Cut.cursor_of_suffix`).
* `window_carry`: a closed row with no SYSCALL on its spans, live at the CALL's predecessor `s`.
  PID 1's last anchor step `e0` splits the history. The row's registers and bytes at `s` are those
  after `e0`, every edge from `e0` on is quiet, and the cursor is the one before `e0`. -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserPrelude Sub.Kept
open Sub.SealSite (QuietEdge)

/-- No measured SYSCALL on a row's spans. -/
abbrev NoSyscall (r : Row) : Prop :=
  Coverage.syscallRows.all (fun row =>
    !((r.live ++ r.anchors).any (fun p => decide (p.lo ≤ row.1) && decide (row.1 ≤ p.hi)))) = true

theorem syscall_rows_reached : Coverage.syscallRows.all (fun r => ReleasePC.reached r.1) = true := by
  decide +kernel

/-- A run edge records no call. -/
theorem run_no_call {y : Edge} {i : StepInputs} (dec : y.decision = .run i) {c : Call}
    (call : y.call = some c) : False := by
  rcases Contracts.Attempt.call_cases call with ⟨a, d, _⟩ | ⟨a, d⟩ <;> rw [dec] at d <;> cases d

/-- The measured SYSCALL of a PID-1 call completing on an edge of a row's stay lies on the row's
spans. -/
theorem stay_call_on {r : Row} {h0 : List Edge} {e0 : Edge} {rest : List Edge} {s : KernelState}
    (src : SourceFacts (h0 ++ e0 :: rest) s)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p)
    {y : Edge} (mem : y ∈ rest) {c : Call} (call : y.call = some c) (pid : c.tid = pid1) :
    ∃ pc : Nat, (pc, c.nr) ∈ Coverage.syscallRows ∧
      (r.live ++ r.anchors).any (fun q => decide (q.lo ≤ pc) && decide (pc ≤ q.hi)) = true := by
  obtain ⟨a, b, eq⟩ := List.append_of_mem mem
  have sf := src_prefix src (show h0 ++ e0 :: rest = (h0 ++ e0 :: a) ++ y :: b by simp [eq])
  obtain ⟨task, entry, pc, found, carries, ret, row, here, rip⟩ :=
    Sub.SealSite.call_site_of_machine sf.machine call pid
  have reached := List.all_eq_true.mp syscall_rows_reached _ row
  dsimp only at reached
  obtain ⟨p, pm, lo, hi, _⟩ := stay a y b eq _ here (by rw [rip]; exact reached)
  rw [rip] at lo hi
  exact ⟨pc.toNat, row, List.any_eq_true.mpr ⟨p, pm, by simp [lo, hi]⟩⟩

/-- A row's anchor step and its stay complete no PID-1 call when no SYSCALL lies on its spans
(`row_quiet'` on source facts). -/
theorem row_quiet_src {r : Row} (off : NoSyscall r) {h0 : List Edge} {e0 : Edge} {rest : List Edge}
    {s : KernelState} {i : StepInputs} (src : SourceFacts (h0 ++ e0 :: rest) s)
    (dec : e0.decision = .run i)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) :
    ∀ y ∈ e0 :: rest, QuietEdge y := by
  intro y mem c call pid
  rcases List.mem_cons.mp mem with rfl | m
  · exact (run_no_call dec call).elim
  · exfalso
    obtain ⟨pc, row, onAny⟩ := stay_call_on src stay m call pid
    have o := List.all_eq_true.mp off _ row
    dsimp only at o
    rw [onAny] at o
    exact absurd o (by decide)

/-- A quiet edge completes no session write. -/
theorem not_done {y : Edge} (quiet : QuietEdge y) : ¬ FrameRelease.Done y := by
  rintro ⟨c, n, call, pid, _, res, _⟩
  rw [quiet c call pid] at res
  cases res

/-- Along the tail after the boot ingress edge, a stretch whose edges carry no stream keeps the
session stream. -/
private theorem raw_segment {h s w preB eB tail} (inv : Invariant installed h s w)
    (cut : h = preB ++ eB :: tail)
    (steps : ∀ a y b, tail = a ++ y :: b → (monAt installed (preB ++ eB :: a ++ [y])).valid = true →
      rawAt installed (preB ++ eB :: a ++ [y]) =
        rawAt installed (preB ++ eB :: a) ++ FrameRawLive.counted installed y)
    {a0 seg : List Edge} (split : tail = a0 ++ seg)
    (silent : ∀ y ∈ seg, ∀ id bs, SocketOp.stream id bs ∉ y.events.filterMap installed.vsock.output) :
    rawAt installed (preB ++ eB :: (a0 ++ seg)) = rawAt installed (preB ++ eB :: a0) := by
  suffices prefixes : ∀ n (p q : List Edge), p.length = n → seg = p ++ q →
      rawAt installed (preB ++ eB :: (a0 ++ p)) = rawAt installed (preB ++ eB :: a0) by
    exact prefixes _ seg [] rfl (by simp)
  intro n
  induction n with
  | zero =>
    intro p q len _
    rw [List.eq_nil_of_length_eq_zero len, List.append_nil]
  | succ n ih =>
    intro p q len hq
    have ne : p ≠ [] := by rintro rfl; simp at len
    obtain ⟨p, y, rfl⟩ : ∃ p' y, p = p' ++ [y] :=
      ⟨p.dropLast, p.getLast ne, (List.dropLast_concat_getLast ne).symm⟩
    have plen : p.length = n := by simpa using len
    have mem : y ∈ seg := by rw [hq]; simp
    have whole : h = (preB ++ eB :: (a0 ++ p)) ++ y :: q := by rw [cut, split, hq]; simp
    obtain ⟨_, after⟩ := FrameRawLive.inv_after inv whole
    have step := steps (a0 ++ p) y q (by rw [split, hq]; simp) after.endpoint.monitor
    have counted : FrameRawLive.counted installed y = .empty := by
      unfold FrameRawLive.counted
      split
      · rw [List.filterMap_eq_nil_iff.mpr (fun op opMem => ?_)]
        · rfl
        · cases op with
          | stream id bs => exact (silent y mem id bs opMem).elim
          | _ => rfl
      · rfl
    have shape : preB ++ eB :: (a0 ++ (p ++ [y])) = preB ++ eB :: (a0 ++ p) ++ [y] := by simp
    rw [shape, step, counted, ByteArray.append_empty]
    exact ih p (y :: q) plen (by rw [hq]; simp)

/-- No session byte arrives on a suffix of the history that completes no session write, at a
frame CALL's arrival. -/
theorem raw_of_window {h s w i u es pre win} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (on : Control.selected u) (target : u.RIP.toNat ∈ ReleasePC.frameWrites)
    (split : h = pre ++ win) (noDone : ∀ y ∈ win, ¬ FrameRelease.Done y) :
    rawAt installed h = rawAt installed pre := by
  obtain ⟨preB, eB, tail, cut, empty, _, steps, release⟩ :=
    FrameRelease.tail_release inv src sel run on target
  -- a stretch of the tail inside the window carries no stream
  have silent : ∀ a0 seg, tail = a0 ++ seg → (∀ y ∈ seg, y ∈ win) →
      ∀ y ∈ seg, ∀ id bs, SocketOp.stream id bs ∉ y.events.filterMap installed.vsock.output := by
    intro a0 seg eq inside y mem id bs stream
    obtain ⟨p, q, hp⟩ := List.append_of_mem mem
    obtain ⟨z, zm, done⟩ := release (a0 ++ p) y q (by rw [eq, hp]; simp) id bs stream
    exact noDone z (inside z (by rw [hp]; exact List.mem_append_right _ zm)) done
  rcases List.append_eq_append_iff.mp (split.symm.trans cut) with ⟨a', hpre, hwin⟩ | ⟨c', hpre, htail⟩
  · -- the ingress edge lies inside the window: the stream is empty at both ends
    have whole := raw_segment inv cut steps (a0 := []) (seg := tail) (by simp)
      (silent [] tail (by simp) (fun y m => by rw [hwin]; simp [m]))
    simp only [List.nil_append] at whole
    have atEnd : rawAt installed h = .empty := by rw [cut, whole]; exact empty
    have le := Cut.rawAt_mono_prefix (a := pre) (b := preB ++ [eB]) ⟨a' ++ [eB], by rw [hpre]; simp⟩
    rw [empty] at le
    have atStart : rawAt installed pre = .empty :=
      ByteArray.size_eq_zero_iff.mp (Nat.le_zero.mp (by simpa using le))
    rw [atEnd, atStart]
  · cases c' with
    | nil =>
      -- the window starts with the ingress edge
      simp only [List.append_nil] at hpre
      simp only [List.nil_append] at htail
      have whole := raw_segment inv cut steps (a0 := []) (seg := tail) (by simp)
        (silent [] tail (by simp) (fun y m => by rw [← htail]; exact List.mem_cons_of_mem _ m))
      simp only [List.nil_append] at whole
      have atEnd : rawAt installed h = .empty := by rw [cut, whole]; exact empty
      have le := Cut.rawAt_mono_prefix (a := pre) (b := preB ++ [eB]) ⟨[eB], by rw [hpre]⟩
      rw [empty] at le
      have atStart : rawAt installed pre = .empty :=
        ByteArray.size_eq_zero_iff.mp (Nat.le_zero.mp (by simpa using le))
      rw [atEnd, atStart]
    | cons x a0 =>
      -- the window lies after the ingress edge
      simp only [List.cons_append, List.cons.injEq] at htail
      obtain ⟨rfl, htail⟩ := htail
      have whole := raw_segment inv cut steps (a0 := a0) (seg := win) htail
        (silent a0 win htail (fun y m => m))
      rw [cut, htail, whole, hpre]

/-- The cursor at a frame CALL's arrival is the one at the start of a suffix that completes no
session write. -/
theorem cursor_of_window {h s w i u es pre win s0 w0} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (on : Control.selected u) (target : u.RIP.toNat ∈ ReleasePC.frameWrites)
    (split : h = pre ++ win) (inv0 : Invariant installed pre s0 w0)
    (noDone : ∀ y ∈ win, ¬ FrameRelease.Done y) : w = w0 ∧ rawAt installed h = rawAt installed pre := by
  have raw := raw_of_window inv src sel run on target split noDone
  subst split
  exact ⟨Cut.cursor_of_suffix inv0 inv (congrArg records raw) raw, raw⟩

/-- The window carry. A closed row with no SYSCALL on its spans is live at `s`, the predecessor of
a frame CALL. PID 1's last anchor step `e0` splits the history: the row's registers and bytes at
`s` are those after `e0`, every edge from `e0` on is quiet, and the cursor and the session stream
are those before `e0`. -/
theorem window_carry (r : Row) (closed : r.closed = true)
    (hand : ∀ pc ∈ r.byHand, OwnStepKeeps r pc) (calls : ∀ p ∈ r.live, CallMisses r p)
    (never : ∀ p ∈ r.dead, Never p) (off : NoSyscall r)
    {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (on : Control.selected u) (target : u.RIP.toNat ∈ ReleasePC.frameWrites)
    (live : ∃ p ∈ r.live, onSpan h (Machine.ThreadContext.capture s) p) :
    ∃ h0 e0 w0 rest i0, h = h0 ++ e0 :: rest ∧ Invariant installed h0 e0.before w0 ∧
      SourceFacts h0 e0.before ∧ Control.selected e0.before ∧ e0.decision = .run i0 ∧
      Engine.step P e0.before (.run i0) = .next e0.after e0.events ∧ r.Anchored h0 e0 ∧
      (∀ reg ∈ r.regs, (Machine.ThreadContext.capture s).get reg = e0.after.regValue reg) ∧
      (∀ a, r.Q a → Control.gateByte s a = Control.gateByte e0.after a) ∧
      (∀ y ∈ e0 :: rest, QuietEdge y) ∧ w = w0 ∧ rawAt installed h = rawAt installed h0 := by
  obtain ⟨h0, e0, w0, rest, i0, split, inv0, dec, sel0, anch, regs, bytes, stay, _⟩ :=
    Row.holds_src r closed hand calls never inv src _ (here_capture sel) live
  have src' : SourceFacts (h0 ++ e0 :: rest) s := split ▸ src
  have quiet := row_quiet_src off src' dec stay
  have step0 := PhaseSrc.anchor_step inv split dec
  obtain ⟨same, raw⟩ := cursor_of_window inv src sel run on target split inv0
    (fun y m => not_done (quiet y m))
  exact ⟨h0, e0, w0, rest, i0, split, inv0, src_prefix src split, sel0, dec, step0, anch, regs,
    bytes, quiet, same, raw⟩

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
