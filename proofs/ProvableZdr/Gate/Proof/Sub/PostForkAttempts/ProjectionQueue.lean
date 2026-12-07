import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.Skipped
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReadIndices
import ProvableZdr.Gate.Contracts.Attempt.Derive

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser Pid1OpenSites.Launch Contracts.Attempt

set_option quotPrecheck false
local notation "KillCall" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.killCall

private theorem quietPrefix {tid : Tid} {xs tail : List Edge} (quiet : ∀ y ∈ xs, KillCall tid y = false) :
    deadlinePrefix tid (xs ++ tail) = (deadlinePrefix tid tail).map (xs ++ ·) := by
  have bk : beforeKill tid (xs ++ tail) = xs ++ beforeKill tid tail :=
    List.takeWhile_append_of_pos (fun x hx => by simp [quiet x hx])
  rw [deadlinePrefix_split,deadlinePrefix_split,bk,List.length_append,drop_length_add_append]
  cases cutRest tid (tail.drop (beforeKill tid tail).length) <;> simp [List.append_assoc]

/-- Both the exec search and the kill search start this incarnation after its
fork. The returned list is precisely the part of the fork suffix inspected by
the observer. -/
theorem forkPrefixSearch {h s w i q prior fork suffix f tid}
    (inv : Invariant installed h s w) (active : Active h i q) (child : q.child = some tid)
    (split : attemptEdges (history h) q = prior ++ fork :: suffix)
    (seen : fork.call = some f) (pid : f.tid = pid1) (nr : f.nr = 57) (res : f.result = some (Int.ofNat tid.val)) :
    let front := prior ++ [fork]
    let es := attemptEdges (history h) q
    (∀ x ∈ front, executed x tid = false) ∧
      deadlinePrefix tid es = (deadlinePrefix tid suffix).map (front ++ ·) := by
  have lo := ((inv.endpoint.refined.attempts.processes i q active.2).child _ child).1
  have other : tid ≠ pid1 := by intro eq; have one : tid.val = 1 := congrArg Tid.val eq; omega
  have quiet k (lt : k < h.length) := Proof.Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt lt)
  obtain ⟨noFork,noKill,_⟩ := Proof.Launch.attempt_fork_window installed (history h)
    inv.endpoint.monitor quiet active.2 split seen pid nr res (by omega)
  have nonempty : attemptEdges (history h) q ≠ [] := by rw [split]; simp
  have start := Proof.Launch.attempt_begin_no_child installed (history h) inv.endpoint.monitor quiet active.2 nonempty
  obtain ⟨base,tail,hist,baseEq,_,_⟩ := KfSigkill.site inv active.2 split seen pid nr res (by omega)
  have none_ := MarkerHistory.before_fork (hist ▸ inv) other (baseEq ▸ start) noFork
  constructor
  · intro x mem
    rcases List.mem_append.mp mem with earlier | end_
    · exact none_ x earlier
    · cases List.mem_singleton.mp end_; exact MarkerHistory.parent_call seen pid other
  · rw [show attemptEdges (history h) q = (prior ++ [fork]) ++ suffix by simpa using split]
    apply quietPrefix
    intro x mem
    cases kill : KillCall tid x with
    | false => rfl
    | true =>
      obtain ⟨c,call,who,num,_⟩ := killCall_call kill
      rcases List.mem_append.mp mem with earlier | end_
      · exact (noKill x earlier c call who num).elim
      · cases List.mem_singleton.mp end_; cases Option.some.inj (seen.symm.trans call); omega

/-- For a run that reached exec, the cut queue is the queue after an actual
edge in the searched fork suffix. No child turn between this edge and the
end of that search was selected. -/
theorem projectedQueueAnchor {tr q run front xs}
    (proj : childProjection tr q = some run) (started : run.jointStart.isSome = true)
    (cut : (deadlinePrefix run.tid (attemptEdges tr q)).getD (attemptEdges tr q) = front ++ xs)
    (hidden : ∀ x ∈ front, executed x run.tid = false) :
    ∃ l z t, xs = l ++ z :: t ∧ cutQueue run = Llama2c.pipeBytes z.after run.sink ∧
      ∀ x ∈ t, childSelected run.tid x = false := by
  have child := projectionTid proj
  have sink := projectionSink proj
  cases src : q.pipes[0]? with
  | none => simp [childProjection,child,src] at proj
  | some source =>
    unfold childProjection at proj
    simp only [child,src,sink,Option.bind_eq_bind,Option.bind_some,cut] at proj
    let skip := fun x : Edge => !executed x run.tid
    have skipFront : ∀ x ∈ front, skip x := fun x mem => by simp [skip,hidden x mem]
    rw [List.dropWhile_append_of_pos skipFront] at proj
    have window := (List.takeWhile_append_dropWhile (p := skip) (l := xs)).symm
    cases shape : xs.dropWhile skip with
    | nil =>
      rw [shape] at proj
      simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at proj
      obtain ⟨_,_,eq⟩ := proj
      have no := congrArg ChildRun.jointStart eq
      change none = run.jointStart at no
      simp [←no] at started
    | cons exec rest =>
      rw [shape] at proj window
      have eq := Option.some.inj proj
      have joint : some exec.after = run.jointStart := congrArg ChildRun.jointStart eq
      have steps : rest.filter (childSelected run.tid) = run.steps := congrArg ChildRun.steps eq
      obtain ⟨pre,z,t,split,skipT,queue⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitingSinkProof
        ProvableZdr.Gate.Proof.Extra.EngineReplay.last_selected) (childSelected run.tid) run.sink exec rest
      refine ⟨xs.takeWhile skip ++ pre,z,t,by simpa [split,List.append_assoc] using window,?_,skipT⟩
      rw [cutQueue,←joint,←steps]
      cases last : (rest.filter (childSelected run.tid)).getLast? <;>
        simpa [FrameProofs.sinkAtEnd,last] using queue

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
