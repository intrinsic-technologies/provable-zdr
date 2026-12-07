import ProvableZdr.Gate.Proof.Sub.PhaseWindows.Writer
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalPipes

/-! # Attribution of pipe growth after the fork

The writer classification supplies the call and its file. The attempt monitor distinguishes
the parent's input, the reporter's status byte, and the engine's output. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude Contracts.Attempt
/-- Kernel classification at an empty pipe. Only a pre-exec child's one-byte scalar
write needs its recorded result. Larger writes can fill a pipe and remain blocked. -/
def GatePipeGrowth : Prop :=
  ∀ {h : List Edge} {w : Cursor} (e : Edge), Invariant installed h e.before w →
    SourceFacts h e.before → Engine.step P e.before e.decision = .next e.after e.events →
    ∀ id, Llama2c.pipeBytes e.before id = [] → Llama2c.pipeBytes e.after id ≠ [] →
      ∃ c f, e.call = some c ∧ (c.nr = 1 ∨ c.nr = 20) ∧ e.callFile c = some f ∧
        f.target = .pipe id ∧ (c.tid ≠ pid1 → childExecutable e.before c.tid ≠ some 4 →
          c.nr = 1 → c.args.arg3 = 1 → c.result = some 1)

private theorem resumable_of_call {e : Edge} {c : Call} (call : e.call = some c) :
    (Extra.taskResume? e.before c.tid).isSome = true := by
  cases d : e.decision with
  | reply a =>
    obtain ⟨ref, _, _⟩ := call_reply d call
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup ref
    simp [Extra.taskResume?, found, phase]
  | resume t a =>
    obtain ⟨eq, task, entry, wait, found, phase, _⟩ := call_resume d call
    simp [eq, Extra.taskResume?, found, phase]
  | _ => simp [Edge.call, d] at call

/-- At a suffix edge, classify the writer using the active monitor entry and the three
distinct pipes named by this fork. -/
theorem fill_at (growth : GatePipeGrowth)
    {h : List Edge} {s : KernelState} {w : Cursor} {idx : Nat} {q : Attempt} {tid : Tid}
    {status : PipeId} {prior : List Edge} {fork : Edge} {suffix : List Edge} {c : Call}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (index : (monAt installed h).attempts[idx]? = some q) (child : q.child = some tid)
    (pipe : q.pipes[2]? = some status) (split : attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix)
    (call : fork.call = some c) (who : c.tid = pid1) (nr : c.nr = 57)
    (result : c.result = some (Int.ofNat tid.val)) {k : Nat} {e : Edge} {id : PipeId} (atK : suffix[k]? = some e)
    (before : Llama2c.pipeBytes e.before id = []) (after : Llama2c.pipeBytes e.after id ≠ []) :
    (id = status → preExecObservation tid status e = some .markerWritten) ∧
    (q.pipes[1]? = some id → ∃ j ≤ k, ∃ x, suffix[j]? = some x ∧ executed x tid = true) := by
  obtain ⟨lo, _, _⟩ := (inv.endpoint.refined.attempts.processes idx q index).child tid child
  obtain ⟨base, rest, hist, baseAt, rfl, empty⟩ := site inv index split call who nr result (by omega)
  let tr : Trace := ⟨h, none⟩
  let n := q.finishAt.getD h.length + 1
  have full : tr.edges = base ++ prior ++ fork :: (suffix ++ tr.edges.drop n) := by
    simpa [tr, n, List.append_assoc] using hist
  have quiet : ∀ j < h.length, Launch.Send82Quiet (monAt installed (h.take j)) :=
    fun j hj => Launch.send82Quiet_of_invariant inv j (Nat.le_of_lt hj)
  have lt := (List.getElem?_eq_some_iff.mp atK).1
  obtain ⟨_, _, _, _, activeAt, _, pipesAt⟩ := Launch.attempt_fork_window installed tr
    inv.endpoint.monitor quiet index split call who nr result (by omega)
  have cut := take_after_fork (tr := tr) split rfl baseAt full (k := k) (Nat.le_of_lt lt)
  have firstAt := List.getElem?_eq_getElem (show 0 < suffix.length by omega)
  have firstState := (MarkerHistory.stateAt_read (CallSetup.last_segment (e := fork) (hist ▸ inv.reached)).2
    firstAt).1
  have track := (src.past (split_at hist firstAt)).1.2.childTrack
  simp only [List.take_zero] at track
  change fork.after = _ at firstState
  rw [← firstState] at track
  obtain ⟨p, birth⟩ := Extra.ChildTrack.birth_at_fork track empty call who
    nr result (by omega)
  obtain ⟨_, _, _, _, ⟨q0, active, rec, _, input0, output0, status0⟩, _, io, si, so, _⟩ := birth
  have zero := take_after_fork (tr := tr) split rfl baseAt full (k := 0) (Nat.zero_le _)
  simp only [Nat.add_zero, List.take_zero, List.append_nil] at zero
  have atZero := (activeAt (prior.length + 1) (by omega)).1
  rw [← Nat.add_assoc, zero, active] at atZero
  cases Option.some.inj atZero
  obtain ⟨qF, recF, pipesF, _⟩ := pipesAt 0 (Nat.zero_le _)
  simp only [Nat.add_zero, zero] at recF
  cases Option.some.inj (rec.symm.trans recF)
  rw [pipesF] at input0 status0 output0
  obtain rfl := Option.some.inj (status0.symm.trans pipe)
  let pre := ((base ++ prior) ++ [fork]) ++ suffix.take k
  have splitE := split_at hist atK
  have cutE : h = pre ++ e :: (suffix.drop (k + 1) ++ h.drop n) := by
    simpa [pre, n, List.append_assoc] using splitE
  obtain ⟨⟨_, invE⟩, srcE, step⟩ := facts_at inv src cutE
  obtain ⟨_, invAfter⟩ := Contracts.Reply.after_edge inv cutE
  obtain ⟨wr, file, seen, kind, fd, target, oneByte⟩ := growth e invE srcE step id before after
  obtain ⟨qk, record, pipes, owner⟩ := pipesAt k (Nat.le_of_lt lt)
  rw [cut] at record
  have activeK := (activeAt (prior.length + 1 + k) (by omega)).1
  rw [show q.beginAt + 1 + (prior.length + 1 + k) = q.beginAt + 1 + prior.length + 1 + k by omega,
    cut] at activeK
  by_cases parent : wr.tid = pid1
  · have perm := (inv.edges e (by rw [cutE]; simp)).permitted wr seen
    have one : wr.nr = 1 := kind.resolve_right (fun vec => by simpa [parent, vec] using perm.1)
    obtain ⟨input, _⟩ := Sub.PhaseWindows.parent_pipe_write seen parent one invAfter.endpoint.monitor
      activeK record fd target
    rw [pipes, input0] at input
    obtain rfl := Option.some.inj input
    exact ⟨fun eq => (si eq.symm).elim, fun out => (io (Option.some.inj (out.symm.trans output0))).elim⟩
  · obtain ⟨own, engineWrite, gateWrite⟩ := Sub.PhaseWindows.child_pipe_write seen parent kind
      invAfter.endpoint.channels.channel invAfter.endpoint.monitor activeK record fd target
    rw [owner] at own
    have same := Option.some.inj own
    by_cases engine : childExecutable e.before wr.tid = some 4
    · have written := engineWrite engine
      rw [pipes, output0] at written
      obtain rfl := Option.some.inj written
      refine ⟨fun eq => (so eq.symm).elim, fun _ => Classical.byContradiction fun missing => ?_⟩
      have noExec : ∀ j x, j < k → suffix[j]? = some x → executed x tid = false := by
        intro j x earlier atJ
        cases ex : executed x tid with
        | false => rfl
        | true => exact (missing ⟨j, Nat.le_of_lt earlier, x, atJ, ex⟩).elim
      have gate := gate_at inv src index child split call who nr result atK noExec
        (same.symm ▸ resumable_of_call seen)
      exact gate (same.symm ▸ engine)
    · obtain ⟨written, size⟩ := gateWrite engine
      rw [pipes, status0] at written
      obtain rfl := Option.some.inj written
      have perm := (inv.edges e (by rw [cutE]; simp)).permitted wr seen
      have one : wr.nr = 1 := kind.resolve_right (fun vec => by
        have allowed := perm.1
        unfold childExecutable at engine
        simp [parent, engine, vec] at allowed)
      exact ⟨fun _ => Sub.PhaseWindows.marker_record seen same.symm one size fd target
          (oneByte parent engine one size),
        fun out => (so (Option.some.inj (out.symm.trans output0))).elim⟩

theorem statusFill_of_growth (growth : GatePipeGrowth) : StatusFill := by
  intro h s w idx q tid status prior fork suffix c inv index _ child pipe split call who nr result
    k e atK before after
  exact (fill_at growth inv inv.sourceFacts index child pipe split call who nr result atK before after).1 rfl

theorem outputFill_of_growth (growth : GatePipeGrowth) : OutputFill := by
  intro h s w idx q tid status prior fork suffix c inv index _ child pipe split call who nr result
    output out k e atK before after
  exact (fill_at growth inv inv.sourceFacts index child pipe split call who nr result atK before after).2 out

end ProvableZdr.Gate.Proof.KfSigkill
