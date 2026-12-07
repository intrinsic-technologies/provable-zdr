import ProvableZdr.Gate.Proof.Machine.Quiet.RestActive
import ProvableZdr.Gate.Proof.Machine.Quiet.RestUnread
import ProvableZdr.Gate.Proof.Sub.MTruncate.Terminal
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.Transport
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecAttempt
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Archive

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserPrelude Contracts.Attempt

private theorem unwaited_output {h : List Edge} {i : Nat} {q : Attempt}
    (row : (monAt installed h).attempts[i]? = some q) (w : q.waited = none) :
    q.drained = false ∧ q.output = .empty := by
  suffices aux : ∀ (rev : List Edge) q, (monAt installed rev.reverse).attempts[i]? = some q →
      q.waited = none → q.drained = false ∧ q.output = .empty by
    exact aux h.reverse q (by simpa using row) w
  intro rev
  induction rev with
  | nil => intro q row; simp [monAt, monitor] at row
  | cons e rest ih =>
    intro q row w
    rw [List.reverse_cons] at row
    rcases unwaited_back row w with born | ⟨old, was, before, _, drained, output⟩
    · exact born.2
    · obtain ⟨d, o⟩ := ih old was before
      exact ⟨drained.symm.trans d, output.symm.trans o⟩

private theorem unwaited_prefix {pre tail : List Edge} {i : Nat} {q : Attempt}
    (row : (monAt installed (pre ++ tail)).attempts[i]? = some q)
    (w : q.waited = none) (lt : q.beginAt < pre.length) :
    ∃ old, (monAt installed pre).attempts[i]? = some old ∧ old.waited = none := by
  suffices aux : ∀ (rev : List Edge) q, (monAt installed (pre ++ rev.reverse)).attempts[i]? = some q →
      q.waited = none → q.beginAt < pre.length → ∃ old, (monAt installed pre).attempts[i]? = some old ∧ old.waited = none by
    exact aux tail.reverse q (by simpa using row) w lt
  intro rev
  induction rev with
  | nil => intro q r w _; exact ⟨q, by simpa using r, w⟩
  | cons e rest ih =>
    intro q r w lt
    rw [List.reverse_cons, ← List.append_assoc] at r
    rcases unwaited_back r w with ⟨birth, _⟩ | ⟨old, was, before, b, _⟩
    · simp only [List.length_append] at birth
      omega
    · exact ih old was before (b ▸ lt)

theorem sinkRead_call {reader sink} {e : Edge} {bytes : ByteArray}
    (read : sinkRead? reader sink e = some bytes) :
    ∃ c f, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 0 ∧ e.callFile c = some f ∧
      f.target = .pipe sink ∧ c.args.arg3 ≠ 0 ∧ returnedBytes e c c.args.arg2 = some bytes := by
  unfold sinkRead? at read
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at read
  obtain ⟨c, call, _, first, f, file, _, second, returned⟩ := read
  unfold guard at first second
  split at first <;> try contradiction
  rename_i condition
  split at second <;> try contradiction
  rename_i target
  simp only [Bool.and_eq_true, beq_iff_eq] at condition target
  have pipe : f.target = .pipe sink := by
    have heq := target.1
    cases shape : f.target <;> rw [shape] at heq
    all_goals first
      | (change false = true at heq; contradiction)
      | (change (_ == sink) = true at heq; exact congrArg OpenTarget.pipe (beq_iff_eq.mp heq))
  exact ⟨c, f, call, condition.1.1.1, condition.1.1.2, file, pipe, by simpa using condition.1.2, returned⟩

private theorem no_sinkRead {h : List Edge} {i : Nat} {q : Attempt}
    (valid : (monAt installed h).valid = true)
    (sq : ∀ k < h.length, Launch.Send82Quiet (monAt installed (h.take k)))
    (row : (monAt installed h).attempts[i]? = some q) (w : q.waited = none)
    (reader : OpenFileId) (sink : PipeId) (x : Edge) (mem : x ∈ attemptEdges (history h) q) :
    sinkRead? reader sink x = none := by
  cases read : sinkRead? reader sink x with
  | none => rfl
  | some bytes =>
    obtain ⟨c, f, call, who, nr, file, pipe, _, copied⟩ := sinkRead_call read
    have result := returned_count copied
    obtain ⟨j, atJ⟩ := List.getElem?_of_mem mem
    obtain ⟨bound, atX⟩ := attemptEdges_get atJ
    let k := q.beginAt + 1 + j
    change h[k]? = some x at atX
    have hk := (List.getElem?_eq_some_iff.mp atX).1
    have begin : q.beginAt < k := by dsimp [k]; omega
    have early : q.beginAt < (h.take k).length := by simpa [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)] using begin
    obtain ⟨old, got, nw⟩ := unwaited_prefix (pre := h.take k) (tail := h.drop k)
      (by simpa using row) w early
    have active := (Launch.attempt_birth_and_active installed h valid sq row).2.2.2 k
      (by omega) (Nat.le_of_lt hk) (fun f fin => by simpa [k, fin] using bound)
    have after := Sub.MTruncate.monAt_valid_take valid (k+1)
    rw [Sub.MTruncate.monAt_take_succ installed h atX] at after
    have waited := Sub.KfFields.SinkMonitor.observe_pipe_read active.1 got call who nr file pipe result
      (Int.natCast_nonneg _) after
    simp [nw] at waited

/-- A live child makes the active row unwaited. Even a newly formed projection has
an empty read history, since each successful PID-1 pipe read requires a prior wait. -/
theorem active_live_drains {h s w d u es} (inv : Invariant installed h s w)
    (quiet : NoEmission h s d u es) {i : Nat} {q : Attempt} {child : Tid}
    (act : (monAt installed h).active = some i) (row : (monAt installed h).attempts[i]? = some q)
    (kid : q.child = some child) (live : (s.external.task? child).isSome = true) :
    AttemptDrains (history (h ++ [⟨s,d,u,es⟩])) q := by
  let e := Edge.mk s d u es
  let g := h ++ [e]
  have ne : child ≠ pid1 := by
    rintro rfl
    exact (by decide : ¬ 1 < pid1.val) ((inv.endpoint.refined.attempts.processes i q row).child _ kid).1
  have tracked := (inv.endpoint.refined.lifetime.domain.task child
    (Std.TreeMap.mem_iff_isSome_getElem?.mpr live)).resolve_left ne
  have nw := Sub.KfFields.SinkMonitor.unwaited_of_outstanding inv.endpoint.monitor act row tracked.symm
  obtain ⟨dry, output⟩ := unwaited_output row nw
  refine ⟨?_, fun drained => (Bool.noConfusion (dry.symm.trans drained))⟩
  intro run projected
  have pipes := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildExecAttempt
    ProvableZdr.Gate.Proof.Extra.ChildTrack.projection_pipes) projected
  obtain ⟨reader, birth⟩ := inv.endpoint.refined.attempts.reader i q row run.sink pipes.2
  have windows := ReadParts.strictWindow_of_invariant inv
  have fin := (windows.win.open_iff i q row).mpr act
  have append := Extra.EngineReplay.window_snoc (e := e) fin fin rfl (windows.lt i q row).1
  have vv : (monAt installed g).valid = true := by rw [show monAt installed g = _ from quiet.2.2.2.2]; exact inv.endpoint.monitor
  have rr : (monAt installed g).attempts[i]? = some q := by rw [show monAt installed g = _ from quiet.2.2.2.2]; exact row
  have sq (k : Nat) (lt : k < g.length) : Launch.Send82Quiet (monAt installed (g.take k)) := by
    have le : k ≤ h.length := by simp only [g, List.length_append, List.length_singleton] at lt; omega
    rw [show g.take k = h.take k from List.take_append_of_le_length le]
    exact Launch.send82Quiet_of_invariant inv k le
  have noRead := no_sinkRead vv sq rr nw reader run.sink
  have noReads : drainReads (history g) q reader run.sink = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro pair member
    simp [noRead pair.1 (List.fst_mem_of_mem_zipIdx member)]
  refine ⟨reader, Sub.ParkedPid1.outputReader_append append birth, ?_, ?_, ?_, ?_, ?_⟩
  · intro x member answers bytes resumed hit
    rw [noRead x member] at hit
    contradiction
  · intro j chunk member
    rw [noReads] at member
    contradiction
  · rw [noReads]
    exact .nil _
  · rw [noReads, output]
    rfl
  · intro eof
    simp [dry] at eof

end ProvableZdr.Gate.Proof.QuietRest
