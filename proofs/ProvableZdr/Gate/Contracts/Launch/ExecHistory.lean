import ProvableZdr.Gate.Proof.FaithfulFacts
import ProvableZdr.Gate.Contracts.Launch.ExecMetadata

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser

/-- The state retained by the projection is the post-state of an actual child
exec in this trace, even when a deadline cuts off a later portion. -/
theorem exec_of_projection {tr q run joint} (projected : childProjection tr q = some run)
    (start : run.jointStart = some joint) :
    ∃ exec, tr.edges[projectionExecIndex tr q run.tid]? = some exec ∧ executed exec run.tid = true ∧ exec.after = joint := by
  unfold childProjection at projected
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at projected
  obtain ⟨tid,_,source,_,sink,_,projected⟩ := projected
  let es := attemptEdges tr q
  let cut := (deadlinePrefix tid es).getD es
  split at projected
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at projected
    obtain ⟨_,_,rfl⟩ := projected
    cases start
  next exec tail eq =>
    have eq : cut.dropWhile (fun e => !executed e tid) = exec :: tail := eq
    cases projected
    have head := List.head?_dropWhile_not (fun e => !executed e tid) cut
    rw [eq] at head
    have did : executed exec tid = true := by simpa using head
    let before := cut.takeWhile (fun e => !executed e tid)
    have split : before ++ exec :: tail = cut := by
      simpa only [before, ← eq] using (List.takeWhile_append_dropWhile (l := cut) (p := fun e => !executed e tid))
    have inCut : cut[before.length]? = some exec := by
      rw [← split, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have inAttempt : es[before.length]? = some exec := by
      cases bounded : deadlinePrefix tid es with
      | none => simpa only [cut,bounded,Option.getD_none] using inCut
      | some p =>
        have found : p[before.length]? = some exec := by simpa only [cut,bounded,Option.getD_some] using inCut
        rw [(deadlinePrefix_cut bounded).1, List.getElem?_take] at found
        split at found <;> first | exact found | contradiction
    change ((tr.edges.take _).drop (q.beginAt + 1))[before.length]? = some exec at inAttempt
    rw [List.getElem?_drop, List.getElem?_take] at inAttempt
    split at inAttempt <;> first | exact ⟨exec, inAttempt, did, Option.some.inj start⟩ | contradiction

/-- Every edge in an accepted history records the actual kernel step. -/
theorem reached_edge_step {m h s} (reach : Reached m h s) {e : Edge} (member : e ∈ h) :
    Engine.step P e.before e.decision = .next e.after e.events := by
  induction reach with
  | boot => cases member
  | snoc prior step ih =>
    rcases List.mem_append.mp member with earlier | last
    · exact ih earlier
    · obtain rfl := List.mem_singleton.mp last
      exact step

end ProvableZdr.Gate.Proof
