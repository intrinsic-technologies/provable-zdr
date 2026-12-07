import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalSite
import ProvableZdr.Gate.Contracts.Attempt
import ProvableZdr.Gate.Contracts.Launch.StatusCut

/-! # The status and output pipes of a child with no pre-exec outcome

With no pre-exec outcome after the fork (`firstPreExecOutcome = none`), the status pipe and the
output pipe stay empty from the fork through the attempt: both are empty after the fork (the
tracked birth), and `StatusFill` and `OutputFill` name the only edges that fill them, a marker
write and an engine write after the exec. With the read-handler fact `ReadEmpty`, PID 1's read
of the status pipe then returns no byte, so the marker is the EOF. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Contracts.Attempt

/-- Kernel fact (read handler): a PID-1 `read` of a pipe that is empty before the edge returns no
bytes. It blocks (no result), returns 0 at EOF, or fails. -/
def ReadEmpty : Prop :=
  ∀ {h : List Edge} {w : Cursor} (e : Edge) (c : Call) (file : OpenFile) (id : PipeId) (n : Int),
    Invariant installed h e.before w → Engine.step P e.before e.decision = .next e.after e.events →
    e.call = some c → c.tid = pid1 → c.nr = 0 → e.callFile c = some file → file.target = .pipe id →
    Llama2c.pipeBytes e.before id = [] → c.result = some n → n ≤ 0

/-- A pipe that is empty at the start of a path and filled by no edge of it stays empty. -/
theorem stays_empty {start t : KernelState} {suffix tail : List Edge} {id : PipeId}
    (path : CallSetup.DispatcherPath start (suffix ++ tail) t)
    (fresh : Llama2c.pipeBytes start id = [])
    (noFill : ∀ (k : Nat) (e : Edge), suffix[k]? = some e → Llama2c.pipeBytes e.before id = [] →
      Llama2c.pipeBytes e.after id = []) :
    ∀ (k : Nat) (e : Edge), suffix[k]? = some e → Llama2c.pipeBytes e.before id = [] := by
  have cuts : ∀ k ≤ suffix.length,
      Llama2c.pipeBytes (MarkerHistory.stateAt start suffix k) id = [] := by
    intro k
    induction k with
    | zero => intro _; exact fresh
    | succ k ih =>
      intro bound
      have atK := List.getElem?_eq_getElem (show k < suffix.length by omega)
      have align := MarkerHistory.stateAt_read path atK
      rw [align.2]
      exact noFill k _ atK (align.1 ▸ ih (by omega))
  intro k e atK
  have bound := (List.getElem?_eq_some_iff.mp atK).1
  rw [← (MarkerHistory.stateAt_read path atK).1]
  exact cuts k (by omega)

/-- `History.take_after_fork` (private there): the history up to a cut of the attempt suffix. -/
theorem take_after_fork {tr : Trace} {q : Attempt} {n : Nat} {base prior : List Edge} {f : Edge}
    {suffix : List Edge}
    (window : attemptEdges tr q = prior ++ f :: suffix) (endAt : n = q.finishAt.getD tr.edges.length + 1)
    (baseAt : base = (tr.edges.take n).take (q.beginAt+1))
    (hist : tr.edges = base ++ prior ++ f :: (suffix ++ tr.edges.drop n)) {k} (bound : k ≤ suffix.length) :
    tr.edges.take (q.beginAt + 1 + prior.length + 1 + k) = ((base ++ prior) ++ [f]) ++ suffix.take k := by
  have inside : q.beginAt + 1 < (tr.edges.take n).length := by
    apply Nat.lt_of_not_ge
    intro bad
    have none := List.drop_eq_nil_of_le bad
    rw [attemptEdges,← endAt,none] at window
    simp at window
  have size : base.length = q.beginAt+1 := by rw [baseAt,List.length_take,Nat.min_eq_left (Nat.le_of_lt inside)]
  let front := (base ++ prior) ++ [f]
  have len : front.length = q.beginAt + 1 + prior.length + 1 := by simp [front,size,Nat.add_assoc]
  have split : tr.edges = front ++ (suffix ++ tr.edges.drop n) := by simpa [front,List.append_assoc] using hist
  rw [← len,split,List.take_length_add_append,List.take_append_of_le_length bound]

/-- The output pipe of the tracked birth is this attempt's `pipes[1]`, empty after the fork (the
argument of `Extra.ChildTrack.marker_birth`, for the output pipe). -/
theorem output_birth {tr : Trace} {q : Attempt} {idx n : Nat} {tid : Tid} {base prior : List Edge}
    {f : Edge} {suffix : List Edge} {c : Call} {output : PipeId}
    (track : Extra.ChildTrack Extra.ChildTrack.rules ((base ++ prior) ++ [f]) f.after)
    (empty : outstandingChild (base ++ prior) = none)
    (valid : (monAt installed tr.edges).valid = true)
    (quiet : ∀ k < tr.edges.length, Launch.Send82Quiet (monAt installed (tr.edges.take k)))
    (index : (monAt installed tr.edges).attempts[idx]? = some q)
    (window : attemptEdges tr q = prior ++ f :: suffix) (endAt : n = q.finishAt.getD tr.edges.length + 1)
    (baseAt : base = (tr.edges.take n).take (q.beginAt+1))
    (hist : tr.edges = base ++ prior ++ f :: (suffix ++ tr.edges.drop n))
    (call : f.call = some c) (who : c.tid = pid1) (fork : c.nr = 57)
    (result : c.result = some (Int.ofNat tid.val)) (positive : 0 < tid.val)
    (recorded : q.pipes[1]? = some output) (nonempty : 0 < suffix.length) :
    Llama2c.pipeBytes f.after output = [] := by
  obtain ⟨p,born⟩ := Extra.ChildTrack.birth_at_fork track empty call who fork result positive
  obtain ⟨_,_,_,_,⟨q0,active,record,_,_,out,_⟩,_,_,_,_,_,_,_,_,_,_,_,_,fresh,_⟩ := born
  obtain ⟨_,_,_,_,activeAt,_,pipesAt⟩ := Launch.attempt_fork_window installed tr valid quiet index window call who fork result positive
  have cut := take_after_fork window endAt baseAt hist (k := 0) (Nat.zero_le _)
  simp only [Nat.add_zero,List.take_zero,List.append_nil] at cut
  have atIdx := (activeAt (prior.length+1) (by omega)).1
  rw [← Nat.add_assoc,cut,active] at atIdx
  cases Option.some.inj atIdx
  obtain ⟨after,lookup,pipes,_⟩ := pipesAt 0 (Nat.zero_le _)
  simp only [Nat.add_zero,cut] at lookup
  cases Option.some.inj (record.symm.trans lookup)
  rw [pipes,recorded] at out
  cases Option.some.inj out
  exact fresh

/-- No pre-exec outcome on the suffix: no edge of it is an outcome. -/
theorem no_outcome {tid : Tid} {status : PipeId} {suffix : List Edge}
    (pending : firstPreExecOutcome tid status suffix = none) :
    ∀ x ∈ suffix, preExecObservation tid status x = none :=
  List.findSome?_eq_none_iff.mp pending

/-- No pre-exec outcome on the suffix: no exec of the child on it. -/
theorem no_exec {tid : Tid} {status : PipeId} {suffix : List Edge}
    (pending : firstPreExecOutcome tid status suffix = none) :
    ∀ x ∈ suffix, executed x tid = false := by
  intro x mem
  have none := no_outcome pending x mem
  cases ex : executed x tid with
  | false => rfl
  | true => simp [preExecObservation, ex] at none

/-- Both pipes of a child with no pre-exec outcome are empty before every suffix edge. -/
theorem pipes_empty (statusFill : StatusFill) (outputFill : OutputFill)
    {h : List Edge} {s : KernelState} {w : Cursor} {idx : Nat} {q : Attempt} {tid : Tid}
    {status : PipeId} {prior : List Edge} {fork : Edge} {suffix : List Edge} {c : Call}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (index : (monAt installed h).attempts[idx]? = some q) (emitted : q.emittedReply.isSome = true)
    (child : q.child = some tid) (pipe : q.pipes[2]? = some status)
    (split : attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix) (call : fork.call = some c)
    (who : c.tid = pid1) (nr : c.nr = 57) (result : c.result = some (Int.ofNat tid.val))
    (pending : firstPreExecOutcome tid status suffix = none) (nonempty : 0 < suffix.length) :
    (∀ (k : Nat) (x : Edge), suffix[k]? = some x → Llama2c.pipeBytes x.before status = []) ∧
    (∀ o, q.pipes[1]? = some o → ∀ (k : Nat) (x : Edge), suffix[k]? = some x →
      Llama2c.pipeBytes x.before o = []) := by
  obtain ⟨lo, _, _⟩ := (inv.endpoint.refined.attempts.processes idx q index).child tid child
  have valid : (monAt installed h).valid = true := inv.endpoint.monitor
  have hsq : ∀ k < h.length, Launch.Send82Quiet (monAt installed (h.take k)) :=
    fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  obtain ⟨base, rest, hist, baseAt, restAt, empty⟩ := site inv index split call who nr result (by omega)
  have reach : Reached installed ((base ++ prior) ++ fork :: (suffix ++ rest)) s := hist ▸ inv.reached
  have path := (CallSetup.last_segment reach).2
  obtain ⟨y, ys, hsuf⟩ : ∃ y ys, suffix = y :: ys := by
    cases suffix with
    | nil => simp at nonempty
    | cons y ys => exact ⟨y, ys, rfl⟩
  subst hsuf
  have hist' : h = ((base ++ prior) ++ [fork]) ++ y :: (ys ++ rest) := by rw [hist]; simp
  have heldY := (src.past hist').1
  have yBefore : y.before = fork.after := by
    have := (MarkerHistory.stateAt_read path (j := 0) (e := y) (by simp)).1
    exact this.symm
  have track : Extra.ChildTrack Extra.ChildTrack.rules ((base ++ prior) ++ [fork]) fork.after :=
    yBefore ▸ heldY.2.childTrack
  have endAt : (q.finishAt.getD h.length + 1) = q.finishAt.getD (⟨h, none⟩ : Trace).edges.length + 1 :=
    rfl
  have histT : (⟨h, none⟩ : Trace).edges = base ++ prior ++ fork :: ((y :: ys) ++
      (⟨h, none⟩ : Trace).edges.drop (q.finishAt.getD h.length + 1)) := by
    show h = _; rw [← restAt]; simpa [List.append_assoc] using hist
  have statusFresh := (Extra.ChildTrack.marker_birth (tr := ⟨h, none⟩) track empty valid hsq index split
    endAt baseAt histT call who nr result (by omega) pipe (by simp)).1
  constructor
  · apply stays_empty path statusFresh
    intro k e atK before
    refine Classical.byContradiction fun after => ?_
    have obs := statusFill inv index emitted child pipe split call who nr result k e atK before after
    rw [no_outcome pending e (List.mem_of_getElem? atK)] at obs
    cases obs
  · intro o out
    have outFresh := output_birth (tr := ⟨h, none⟩) track empty valid hsq index split endAt baseAt
      histT call who nr result (by omega) out (by simp)
    apply stays_empty path outFresh
    intro k e atK before
    refine Classical.byContradiction fun after => ?_
    obtain ⟨j, _, x, atJ, ex⟩ :=
      outputFill inv index emitted child pipe split call who nr result o out k e atK before after
    rw [no_exec pending x (List.mem_of_getElem? atJ)] at ex
    cases ex

end ProvableZdr.Gate.Proof.KfSigkill
