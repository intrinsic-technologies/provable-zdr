import ProvableZdr.Gate.Proof.Files.ModelHistory
import ProvableZdr.Gate.Proof.Files.ModelExecCut
import ProvableZdr.Gate.Contracts.Launch.ExecStateCheckpoint
import ProvableZdr.Gate.Contracts.Launch.ExecMetadata
import ProvableZdr.Gate.Contracts.Reply.SessionMonitor

/-! # Inode 7 holds the chunks the monitor accepted

The split of `GateContract.exec_launch_state.dataEvidence`.

1. Monitor history (`stored_snoc`): one edge after a valid history leaves the accounted bytes
   alone, is the creating open, or is a PID 1 write that appends the checked buffer.
2. Kernel write (`ModelWriteAppends`, `ModelWriteQuiet`).
3. Parse link (`WrittenWeights`).
4. No other change: the kernel open fact `ModelOpenQuiet`, the empty file after the creating
   open (`good_create_empty`), and the serving phase at the selected exec (`exec_serving`, in
   `ModelExecCut.lean`).
5. Transport (`stored_held`, `data_at_exec`).

External facts are taken as hypotheses here. -/

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open ProvableZdr.Gate.Contracts.Reply (Cls cls)

/-! ## Piece 1: monitor history

`stored`, `Tracked`, `QuietWriter` are in `ModelMonitor.lean`; `stored_snoc` is proved in
`ModelHistory.lean`. -/

/-! ## Piece 2: kernel write -/

/-- NEEDS the kernel write track. A PID 1 write that returned `n > 0` at the end of inode 7
appends the first `n` bytes of the caller's buffer, with dense pages. -/
def ModelWriteAppends : Prop :=
  ∀ (pre : List Edge) (e : Edge) (w : Cursor) (c : Call) (f : OpenFile) (n : Int)
    (old : List UInt8) (bytes : ByteArray),
    Invariant installed pre e.before w →
    Engine.step P e.before e.decision = .next e.after e.events →
    e.call = some c → c.tid = pid1 → c.nr = 1 → e.callFile c = some f → f.target = .file 7 →
    c.result = some n → 0 < n → FileData e.before 7 old → f.offset = old.length →
    memory e.before pid1 c.args.arg2.toNat n.toNat = some bytes →
    FileData e.after 7 (old ++ bytes.toList)

/-- NEEDS the kernel write track. A PID 1 write to inode 7 that has not returned, or that
returned `-EINTR`, left the file alone. -/
def ModelWriteQuiet : Prop :=
  ∀ (pre : List Edge) (e : Edge) (w : Cursor) (c : Call) (f : OpenFile),
    Invariant installed pre e.before w →
    Engine.step P e.before e.decision = .next e.after e.events →
    e.call = some c → c.tid = pid1 → c.nr = 1 → e.callFile c = some f → f.target = .file 7 →
    (c.result = none ∨ c.result = some (-4)) → UnchangedModel e

/-! ## Piece 3: parse link -/

/-- NEEDS the session parse track. At a cut where the session has loaded the model, its
`writeModel` chunks are the authenticated weights. -/
def WrittenWeights (tr : Trace) : Prop :=
  ∀ (pre tail : List Edge) (w : ByteArray) (reqs : List Frame) (keys : Keys) (n : Nat),
    tr.edges = pre ++ tail → weightsOf (received installed tr) = some (w, reqs) →
    (cls (monAt installed pre).session.phase = .ready keys n ∨
      cls (monAt installed pre).session.phase = .serving keys n) →
    modelBytes (monAt installed pre).session = w.toList

/-! ## Piece 4: no other change -/

/-- NEEDS the kernel frame track. PID 1's exclusive create of `/m` leaves an existing inode 7
alone, and so does an open of `/m` that has not returned. -/
def ModelOpenQuiet : Prop :=
  ∀ (pre : List Edge) (e : Edge) (w : Cursor) (c : Call),
    Invariant installed pre e.before w →
    Engine.step P e.before e.decision = .next e.after e.events →
    e.call = some c → c.tid = pid1 → c.nr = 2 →
    memory e.before pid1 c.args.arg1.toNat 3 = some ("/m".toUTF8.push 0) →
    ((c.args.arg2 = 0x800c1 ∧ (e.before.external.fileSystem.contents.get? 7).isSome = true) ∨
      c.result = none) → UnchangedModel e

/-- The creating open leaves inode 7 empty. -/
theorem good_create_empty {h : List Edge} {s : KernelState} {w : Cursor}
    (inv : Invariant installed h s w) {j : Nat} {e : Edge} (pos : h[j]? = some e)
    (good : GoodCreate e) : FileData e.after 7 [] := by
  obtain ⟨fs, parent, name, md, after⟩ := good_effect inv pos good
  refine ⟨{}, ?_, fun i lt => absurd lt (Nat.not_lt_zero i), rfl⟩
  rw [after]
  change (fs.contents.insert 7 (.known 0 {})).get? 7 = _
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self]
  rfl

/-! The serving phase at the selected exec is `exec_serving` in `ModelExecCut.lean`. -/

/-! ## Piece 5: transport -/

/-- Every edge of a reached history is an engine step. -/
theorem edge_step {h : List Edge} {s : KernelState} (reached : Reached installed h s) :
    ∀ e ∈ h, Engine.step P e.before e.decision = .next e.after e.events := by
  induction reached with
  | boot => simp
  | @snoc pre state d u es _ accepted previous =>
    intro e mem
    rcases List.mem_append.mp mem with early | final
    · exact previous e early
    · obtain rfl := List.mem_singleton.mp final
      exact accepted

/-- One edge of an invariant history carries the accounted bytes of inode 7. -/
theorem stored_step (write : ModelWriteAppends) (quietWrite : ModelWriteQuiet)
    (quietOpen : ModelOpenQuiet) {H : List Edge} {S : KernelState} {W : Cursor}
    (inv : Invariant installed H S W) {n : Nat} {e : Edge} (pos : H[n]? = some e)
    (before : Tracked (cls (monAt installed (H.take n)).session.phase) →
      FileData e.before 7 (stored (monAt installed (H.take n))))
    (tracked : Tracked (cls (monAt installed (H.take n ++ [e])).session.phase)) :
    FileData e.after 7 (stored (monAt installed (H.take n ++ [e]))) := by
  have mem : e ∈ H := List.mem_of_getElem? pos
  have step := edge_step inv.reached e mem
  obtain ⟨prior, source⟩ := inv.prefix n e pos
  have only := (inv.edges e mem).files
  have split : H.take n ++ [e] ++ H.drop (n + 1) = H := by
    have next : H.take (n + 1) = H.take n ++ [e] := by rw [List.take_add_one, pos]; rfl
    rw [← next]; exact List.take_append_drop (n + 1) H
  have valid : (monAt installed (H.take n ++ [e])).valid = true :=
    Contracts.Reply.valid_prefix (suffix := H.drop (n + 1)) (by rw [split]; exact inv.endpoint.monitor)
  rcases stored_snoc (H.take n) e valid tracked with ⟨was, same, quiet⟩ | ⟨good, empty⟩ |
      ⟨was, c, f, k, bytes, call, pid, nr, file, target, result, positive, offset, buffer, grown⟩
  · rw [same]
    have held := before was
    refine checkpoint_data_after ?_ held
    rcases only.1 with unchanged | ⟨c, call, pid, shape⟩
    · exact unchanged
    · rcases shape with ⟨nr, flags, path⟩ | ⟨nr, f, file, target⟩
      · refine quietOpen _ e prior c source step call pid nr path ?_
        rcases List.mem_cons.mp flags with create | rest
        · obtain ⟨pages, present, _⟩ := held
          exact .inl ⟨BitVec.eq_of_toNat_eq (show c.args.arg2.toNat = (0x800c1 : BitVec 64).toNat from create),
            by rw [present]; rfl⟩
        · have trunc : c.args.arg2.toNat = 0x80201 := List.mem_singleton.mp rest
          exact .inr ((quiet c call pid).1 nr
            (BitVec.eq_of_toNat_eq (show c.args.arg2.toNat = (0x80201 : BitVec 64).toNat from trunc)))
      · exact quietWrite _ e prior c f source step call pid nr file target
          ((quiet c call pid).2 nr f file target)
  · rw [empty]
    exact good_create_empty inv pos good
  · rw [grown]
    exact write _ e prior c f k _ bytes source step call pid nr file target result positive
      (before was) offset buffer

/-- Inode 7 holds the accounted bytes at every reached prefix of an invariant history. -/
theorem stored_reached (write : ModelWriteAppends) (quietWrite : ModelWriteQuiet)
    (quietOpen : ModelOpenQuiet) {H : List Edge} {S : KernelState} {W : Cursor}
    (inv : Invariant installed H S W) {h : List Edge} {s : KernelState}
    (reached : Reached installed h s) :
    h <+: H → Tracked (cls (monAt installed h).session.phase) →
      FileData s 7 (stored (monAt installed h)) := by
  induction reached with
  | boot ok loaded =>
    intro _ tracked
    exact (show False from tracked).elim
  | @snoc pre state d u es _ accepted previous =>
    intro pfx tracked
    obtain ⟨rest, whole⟩ := pfx
    have pos : H[pre.length]? = some ⟨state, d, u, es⟩ := by rw [← whole]; simp
    have cut : H.take pre.length = pre := by rw [← whole]; simp
    have data := stored_step write quietWrite quietOpen inv pos
      (by rw [cut]; exact previous ⟨[⟨state, d, u, es⟩] ++ rest, by rw [← whole]; simp⟩)
      (by rw [cut]; exact tracked)
    rw [cut] at data
    exact data

/-- Along an invariant history, inode 7 holds the accounted bytes in every tracked phase. -/
theorem stored_held (write : ModelWriteAppends) (quietWrite : ModelWriteQuiet)
    (quietOpen : ModelOpenQuiet) {h : List Edge} {s : KernelState} {w : Cursor}
    (inv : Invariant installed h s w)
    (tracked : Tracked (cls (monAt installed h).session.phase)) :
    FileData s 7 (stored (monAt installed h)) :=
  stored_reached write quietWrite quietOpen inv inv.reached (List.prefix_refl h) tracked

/-- Inode 7 holds the authenticated weights after the selected exec of an attempt whose reply
was emitted. `inside` is `exec_inside`, `other` is `child_not_pid1` (`ModelExecCut.lean`). -/
theorem data_at_exec (write : ModelWriteAppends) (quietWrite : ModelWriteQuiet)
    (quietOpen : ModelOpenQuiet) {tr : Trace} (parse : WrittenWeights tr)
    {last : KernelState} {cursor : Cursor} {i : Nat} {q : Attempt} {tid : Tid} {exec : Edge}
    {weights : ByteArray} {reqs : List Frame}
    (inv : Invariant installed tr.edges last cursor)
    (index : (monitor installed tr).attempts[i]? = some q)
    (emitted : q.emittedReply.isSome = true)
    (found : tr.edges[projectionExecIndex tr q tid]? = some exec)
    (hit : executed exec tid = true)
    (inside : projectionExecIndex tr q tid ≤ q.finishAt.getD tr.edges.length)
    (other : tid ≠ pid1)
    (auth : weightsOf (received installed tr) = some (weights, reqs)) :
    FileData exec.after 7 weights.toList := by
  obtain ⟨keys, n, serving⟩ := exec_serving inv index emitted found hit inside other
  generalize projectionExecIndex tr q tid = k at found serving
  have tracked : Tracked (cls (monAt installed (tr.edges.take k ++ [exec])).session.phase) := by
    rw [serving]; trivial
  have data := stored_step write quietWrite quietOpen inv found (fun was => by
    obtain ⟨prior, source⟩ := inv.prefix k exec found
    exact stored_held write quietWrite quietOpen source was) tracked
  have split : tr.edges = tr.edges.take k ++ [exec] ++ tr.edges.drop (k + 1) := by
    have next : tr.edges.take (k + 1) = tr.edges.take k ++ [exec] := by
      rw [List.take_add_one, found]; rfl
    rw [← next]; exact (List.take_append_drop (k + 1) tr.edges).symm
  have bytes : stored (monAt installed (tr.edges.take k ++ [exec])) =
      modelBytes (monAt installed (tr.edges.take k ++ [exec])).session := by
    simp only [stored, serving]
  rw [bytes, parse (tr.edges.take k ++ [exec]) (tr.edges.drop (k + 1)) weights reqs keys n
    split auth (.inr serving)] at data
  exact data

end ProvableZdr.Gate.Proof.Files
