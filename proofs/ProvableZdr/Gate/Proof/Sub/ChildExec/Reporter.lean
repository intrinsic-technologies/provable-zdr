import ProvableZdr.Gate.Proof.Sub.ChildExec.ImageStepFrame
import ProvableZdr.Gate.Proof.Machine.Extra.ChildMarkerHistory
import ProvableZdr.Gate.Proof.Sub.ChildExec.Route
import ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Contracts.Launch.ExecHistory

/-!
# The reporter's outside-successor property from per-edge image steps

`GateContract.marker_excludes_exec.reporter` is `marked_outside_step` over the
attempt suffix once every suffix edge is an `ImageStep` for the child. The
remaining input is the per-edge image frame `ImageStepFrame`: for an accepted
edge that is not a successful PID-1 fork, an outside child stays outside, the
engine image appears only at the child's own exec, and an absent TID stays
absent.
-/

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser

/-- The frame at every edge of a reached history without a successful PID-1 fork. -/
theorem frames_of_frame (frame : ImageStepFrame) {front suffix rest : List Edge} {last w tid}
    (inv : Invariant installed (front ++ suffix ++ rest) last w) (other : tid ≠ pid1)
    (noFork : ∀ x ∈ suffix, ∀ c n, x.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False) :
    ∀ e ∈ suffix, Extra.ChildTrack.ImageStep e tid := by
  intro e mem
  obtain ⟨pre, post, split⟩ := List.append_of_mem mem
  have whole : front ++ suffix ++ rest = (front ++ pre) ++ e :: (post ++ rest) := by
    simp [split, List.append_assoc]
  rw [whole] at inv
  obtain ⟨v, atE⟩ := inv.prefix (front ++ pre).length e (by simp)
  rw [List.take_left] at atE
  have step := reached_edge_step inv.reached (e := e) (by simp)
  obtain ⟨s, d, u, es⟩ := e
  exact frame atE (reached_machineInv atE) other step (noFork _ mem)

/-- `GateContract.marker_excludes_exec.reporter` from the image frames of the
attempt suffix: the strict outside predicate is inductive along the suffix. -/
theorem reporter_of_frames {tr : Trace} {q : Attempt} {idx n : Nat} {tid : Tid}
    {base prior : List Edge} {fork : Edge} {suffix : List Edge} {c : Call} {status : PipeId}
    {byte : UInt8} {last w}
    (inv : Invariant installed (base ++ prior ++ fork :: (suffix ++ tr.edges.drop n)) last w)
    (valid : (monAt installed tr.edges).valid = true)
    (quiet : ∀ k < tr.edges.length, Launch.Send82Quiet (monAt installed (tr.edges.take k)))
    (index : (monAt installed tr.edges).attempts[idx]? = some q)
    (window : attemptEdges tr q = prior ++ fork :: suffix)
    (endAt : n = q.finishAt.getD tr.edges.length + 1)
    (baseAt : base = (tr.edges.take n).take (q.beginAt+1))
    (hist : tr.edges = base ++ prior ++ fork :: (suffix ++ tr.edges.drop n))
    (call : fork.call = some c) (who : c.tid = pid1) (forkNr : c.nr = 57)
    (result : c.result = some (Int.ofNat tid.val)) (lo : 1 < tid.val)
    (recorded : q.pipes[2]? = some status) (empty : outstandingChild (base ++ prior) = none)
    (fresh : Llama2c.pipeBytes fork.after status = [])
    (peek : ∃ upto pipe, upto ≤ suffix.length ∧
      (MarkerHistory.stateAt fork.after suffix upto).external.pipe? status = some pipe ∧
      pipe.peek 1 = [byte])
    (writer : ∀ i e, suffix[i]? = some e →
      byte ∉ Llama2c.pipeBytes (MarkerHistory.stateAt fork.after suffix i) status →
      byte ∈ Llama2c.pipeBytes (MarkerHistory.stateAt fork.after suffix (i + 1)) status →
      Contracts.Attempt.preExecObservation tid status e = some .markerWritten)
    (frames : ∀ e ∈ suffix, Extra.ChildTrack.ImageStep e tid) :
    ∀ i e, suffix[i]? = some e →
      (MarkerHistory.outsideReporter (MarkerHistory.stateAt fork.after suffix i) tid ∨
        executed e tid = true) →
      MarkerHistory.outsideReporter (MarkerHistory.stateAt fork.after suffix (i + 1)) tid := by
  have other : tid ≠ pid1 := by rintro rfl; exact Nat.lt_irrefl 1 lo
  have marked := Extra.ChildTrack.marker_index fresh peek writer
  obtain ⟨k0, x0, at0, _⟩ := marked
  have nonempty : 0 < suffix.length := by
    have := (List.getElem?_eq_some_iff.mp at0).1; omega
  obtain ⟨_, atFork⟩ := Contracts.Reply.after_edge inv (pre := base ++ prior) (e := fork) rfl
  have channels := Extra.ChildTrack.marker_birth atFork.extra.childTrack empty valid quiet index window
    endAt baseAt hist call who forkNr result (by omega) recorded nonempty
  have inside : ∀ k x, suffix[k]? = some x →
      Contracts.Attempt.preExecObservation tid status x = some .markerWritten →
      ¬ MarkerHistory.outsideReporter (MarkerHistory.stateAt fork.after suffix k) tid := by
    intro k x ix seen
    exact Extra.ChildTrack.marker_before_engine inv valid quiet index window endAt baseAt hist call who
      forkNr result (by omega) other channels.2 ix seen
  obtain ⟨p, birth⟩ := Extra.ChildTrack.birth_at_fork atFork.extra.childTrack empty call who forkNr result
    (by omega)
  have start := Extra.ChildTrack.birth_gate birth (reached_machineInv atFork) other
  have noFork := (Launch.attempt_fork_window installed tr valid quiet index window call who forkNr result
    (by omega)).2.2.2.1
  exact Extra.ChildTrack.marked_outside_step (front := base ++ prior)
    (by simpa only [List.append_assoc] using inv) (fun inv => inv.sourceFacts.extra.childTrack)
    (fun inv => reached_machineInv inv) other noFork start frames inside
    (Extra.ChildTrack.marker_index fresh peek writer)

/-- The reporter leaf from the per-edge image frame. -/
theorem reporter_of_frame (frame : ImageStepFrame) {tr : Trace} {q : Attempt} {idx n : Nat} {tid : Tid}
    {base prior : List Edge} {fork : Edge} {suffix : List Edge} {c : Call} {status : PipeId}
    {byte : UInt8} {last w}
    (inv : Invariant installed (base ++ prior ++ fork :: (suffix ++ tr.edges.drop n)) last w)
    (valid : (monAt installed tr.edges).valid = true)
    (quiet : ∀ k < tr.edges.length, Launch.Send82Quiet (monAt installed (tr.edges.take k)))
    (index : (monAt installed tr.edges).attempts[idx]? = some q)
    (window : attemptEdges tr q = prior ++ fork :: suffix)
    (endAt : n = q.finishAt.getD tr.edges.length + 1)
    (baseAt : base = (tr.edges.take n).take (q.beginAt+1))
    (hist : tr.edges = base ++ prior ++ fork :: (suffix ++ tr.edges.drop n))
    (call : fork.call = some c) (who : c.tid = pid1) (forkNr : c.nr = 57)
    (result : c.result = some (Int.ofNat tid.val)) (lo : 1 < tid.val)
    (recorded : q.pipes[2]? = some status) (empty : outstandingChild (base ++ prior) = none)
    (fresh : Llama2c.pipeBytes fork.after status = [])
    (peek : ∃ upto pipe, upto ≤ suffix.length ∧
      (MarkerHistory.stateAt fork.after suffix upto).external.pipe? status = some pipe ∧
      pipe.peek 1 = [byte])
    (writer : ∀ i e, suffix[i]? = some e →
      byte ∉ Llama2c.pipeBytes (MarkerHistory.stateAt fork.after suffix i) status →
      byte ∈ Llama2c.pipeBytes (MarkerHistory.stateAt fork.after suffix (i + 1)) status →
      Contracts.Attempt.preExecObservation tid status e = some .markerWritten) :
    ∀ i e, suffix[i]? = some e →
      (MarkerHistory.outsideReporter (MarkerHistory.stateAt fork.after suffix i) tid ∨
        executed e tid = true) →
      MarkerHistory.outsideReporter (MarkerHistory.stateAt fork.after suffix (i + 1)) tid := by
  have other : tid ≠ pid1 := by rintro rfl; exact Nat.lt_irrefl 1 lo
  have noFork := (Launch.attempt_fork_window installed tr valid quiet index window call who forkNr result
    (by omega)).2.2.2.1
  have frames := frames_of_frame frame (front := base ++ prior ++ [fork]) (rest := tr.edges.drop n)
    (by simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using inv) other noFork
  exact reporter_of_frames inv valid quiet index window endAt baseAt hist call who forkNr result lo
    recorded empty fresh peek writer frames

end ProvableZdr.Gate.Proof.Sub.ChildExec
