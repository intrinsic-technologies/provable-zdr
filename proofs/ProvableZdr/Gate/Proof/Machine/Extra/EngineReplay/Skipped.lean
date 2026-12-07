import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Archive

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser Contracts.Attempt

set_option quotPrecheck false in
local notation "SentKill" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.killCall
set_option quotPrecheck false in
local notation "Delivery" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.deliveredKill

expose_eqn ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.dyingOfKill as skipped_dying
expose_eqn ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.exits as skipped_exits

/-- An event-free edge that keeps the task and process rows cannot deliver a
deadline kill for that child. -/
theorem noDeliveryOfRows {e : Edge} {tid : Tid} (none : e.events = [])
    (task : e.after.external.task? tid = e.before.external.task? tid)
    (group : e.after.external.process? tid.toProcessId = e.before.external.process? tid.toProcessId) :
    Delivery tid e = false := by
  rw [Contracts.Attempt.deliveredKill_def,Contracts.Attempt.stillAlive_def,skipped_dying,skipped_exits]
  simp only [task,group,none,List.filterMap_nil,List.any_nil,Bool.or_false]
  cases row : e.before.external.task? tid with
  | none => simp
  | some t =>
    cases proc : e.before.external.process? tid.toProcessId with
    | none => simp
    | some p =>
      cases work : t.exitWork <;> cases dead : p.groupExit <;> cases exit : p.exitStatus <;>
        simp [work,dead,exit]

/-- An event-free edge that keeps the process row and the task's exit work cannot deliver a
deadline kill for that child, whatever happens to the task's phase. -/
theorem noDeliveryOfWork {e : Edge} {tid : Tid} (none : e.events = [])
    (work : (e.after.external.task? tid).map Task.exitWork = (e.before.external.task? tid).map Task.exitWork)
    (group : e.after.external.process? tid.toProcessId = e.before.external.process? tid.toProcessId) :
    Delivery tid e = false := by
  rw [Contracts.Attempt.deliveredKill_def,Contracts.Attempt.stillAlive_def,skipped_dying,skipped_exits]
  simp only [group,none,List.filterMap_nil,List.any_nil,Bool.or_false]
  cases row : e.before.external.task? tid with
  | none => simp
  | some t =>
    rw [row] at work
    cases after : e.after.external.task? tid with
    | none => rw [after] at work; cases work
    | some t' =>
      rw [after] at work
      have same : t'.exitWork = t.exitWork := Option.some.inj work
      cases proc : e.before.external.process? tid.toProcessId with
      | none => simp
      | some p =>
        cases w : t.exitWork <;> cases dead : p.groupExit <;> cases exit : p.exitStatus <;>
          simp [w,dead,exit,same]

/-- A decision with neither a kill send nor a delivery cannot change an earlier
deadline cut, including when the trace is still between sending and delivery. -/
theorem ignoredCut {tid : Tid} (window : List Edge) {e : Edge}
    (send : SentKill tid e = false) (delivery : Delivery tid e = false) :
    deadlinePrefix tid (window ++ [e]) = deadlinePrefix tid window := by
  cases old : deadlinePrefix tid window with
  | some cut => exact cut_append [e] old
  | none =>
    rw [deadlinePrefix_split,Option.map_eq_none_iff] at old ⊢
    rcases takeWhile_short_or_all (fun x => !SentKill tid x) window with short | all
    · have before : beforeKill tid (window ++ [e]) = beforeKill tid window := takeWhile_append_of_lt [e] short
      have bounded : (beforeKill tid window).length ≤ window.length := Nat.le_of_lt short
      rw [before,drop_append_of_le [e] bounded]
      revert old
      generalize window.drop (beforeKill tid window).length = rest
      intro old
      rcases takeWhile_short_or_all (fun x => !Delivery tid x) rest with short' | all'
      · rwa [cutRest_append [e] short']
      · have unchanged : (rest ++ [e]).takeWhile (fun x => !Delivery tid x) = rest ++ [e] := by
          rw [takeWhile_append_of_all [e] all']; simp [delivery]
        unfold cutRest
        rw [unchanged]
        cases found : (rest ++ [e]).head? with
        | none => rfl
        | some x =>
          simp only [Option.bind_eq_bind,Option.bind_some]
          by_cases alive : (privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.stillAlive) tid x.before = true <;> simp [alive,guard]
    · have before : beforeKill tid (window ++ [e]) = window ++ [e] := by
        rw [beforeKill,takeWhile_append_of_all [e] all]; simp [send]
      rw [before,List.drop_length]
      rfl

private theorem observedWindows (q : Attempt) (h : List Edge) (e : Edge) :
    attemptEdges (history (h ++ [e])) q = attemptEdges (history h) q ∨
      attemptEdges (history (h ++ [e])) q = attemptEdges (history h) q ++ [e] := by
  by_cases early : q.beginAt < h.length
  · cases close : q.finishAt with
    | none => exact .inr (window_snoc close close rfl early)
    | some n =>
      by_cases done_ : n < h.length
      · left
        simp only [attemptEdges,close,Option.getD_some,List.take_append_of_le_length done_]
      · right
        simp only [attemptEdges,close,Option.getD_some]
        rw [List.take_of_length_le (by simp; omega),List.take_of_length_le (by omega)]
        exact drop_append_of_le _ (by omega)
  · left
    apply Eq.trans (List.drop_eq_nil_iff.mpr ?_) (List.drop_eq_nil_iff.mpr ?_).symm
    all_goals simp [List.length_take] <;> omega

/-- Only the recorded child's delivery, exec and selection affect its projection. -/
theorem skippedProjectionFor {e : Edge} (h : List Edge) (q : Attempt) {tid : Tid}
    (child : q.child = some tid) (send : SentKill tid e = false) (delivery : Delivery tid e = false)
    (exec : executed e tid = false) (skip : ChildSink.selected tid e = false) :
    childProjection (history (h ++ [e])) q = childProjection (history h) q := by
  rcases observedWindows q h e with same | span
  · simp only [childProjection,same]
  unfold childProjection
  simp only [child,Option.bind_eq_bind,Option.bind_some]
  cases q.pipes[0]? <;> simp only [Option.bind_none,Option.bind_some] <;> try rfl
  cases q.pipes[1]? <;> simp only [Option.bind_none,Option.bind_some] <;> try rfl
  rw [span,ignoredCut _ send delivery]
  cases cut : deadlinePrefix tid (attemptEdges (history h) q) with
  | some _ => rfl
  | none =>
    simp only [Option.getD_none,List.dropWhile_append]
    generalize (attemptEdges (history h) q).dropWhile (fun x => !executed x tid) = rest
    have ignored : (privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.childEdge) tid e = false := skip
    cases rest <;> simp [exec,ignored]


theorem skippedObserverAt {e : Edge} (h : List Edge) (q : Attempt)
    (send : ∀ tid, SentKill tid e = false) (delivery : ∀ tid, Delivery tid e = false)
    (exec : ∀ tid, executed e tid = false) (skip : ∀ tid, q.child = some tid → ChildSink.selected tid e = false) :
    (∀ tid, deadlinePrefix tid (attemptEdges (history (h ++ [e])) q) =
      deadlinePrefix tid (attemptEdges (history h) q)) ∧
    childProjection (history (h ++ [e])) q = childProjection (history h) q := by
  constructor
  · intro tid
    rcases observedWindows q h e with same | span
    · exact congrArg _ same
    · exact span ▸ ignoredCut _ (send tid) (delivery tid)
  · cases child : q.child with
    | none => simp [childProjection,child]
    | some tid => exact skippedProjectionFor h q child (send tid) (delivery tid) (exec tid) (skip tid child)

/-- If the edge is skipped by every child window, preserving the field requires
only transporting the current joint source. The archived solo history is unchanged. -/
theorem skippedStepAt {h : List Edge} {e : Edge} (held : EngineReplay h e.before)
    (attempts : (monAt installed (h ++ [e])).attempts = (monAt installed h).attempts)
    (active : (monAt installed (h ++ [e])).active = (monAt installed h).active)
    (outstanding : outstandingChild (h ++ [e]) = outstandingChild h)
    (observer : ∀ (i : Nat) q, (monAt installed h).attempts[i]? = some q → (∀ tid, deadlinePrefix tid (attemptEdges (history (h ++ [e])) q) =
      deadlinePrefix tid (attemptEdges (history h) q)) ∧
      childProjection (history (h ++ [e])) q = childProjection (history h) q)
    (task : ∀ tid, e.after.external.task? tid = e.before.external.task? tid)
    (group : ∀ tid, Unkilled e.after tid ↔ Unkilled e.before tid)
    (image : ∀ tid, childExecutable e.after tid = childExecutable e.before tid)
    (next : ∀ {i q run joint past solo}, Recorded h i q run joint → Current h i q run.tid →
      NextSource run past e.before solo → NextSource run past e.after solo) :
    EngineReplay (h ++ [e]) e.after := by
  have sameRow {i q run joint} : Recorded (h ++ [e]) i q run joint ↔ Recorded h i q run joint := by
    constructor <;> intro row
    · have prior := attempts ▸ row.attempt
      exact ⟨prior,(observer i q prior).2 ▸ row.projection,row.started⟩
    · exact ⟨attempts.symm ▸ row.attempt,(observer i q row.attempt).2.symm ▸ row.projection,row.started⟩
  have sameCurrent {i : Nat} {q tid} (prior : (monAt installed h).attempts[i]? = some q) : Current (h ++ [e]) i q tid ↔ Current h i q tid := by
    simp only [Current,active,outstanding,(observer i q prior).1 tid]
  refine ⟨?_,?_,?_⟩
  · intro tid t child found live engine
    obtain ⟨i,q,run,joint,b,req,weights,loaded,who,row,chosen,out,uncut,boot,launch⟩ :=
      held.locate tid t child (task tid ▸ found) live (image tid ▸ engine)
    exact ⟨i,q,run,joint,b,req,weights,loaded,who,sameRow.mpr row,active.trans chosen,outstanding.trans out,
      ⟨fun alive => ((observer i q row.attempt).1 tid).trans (uncut.mp ((group tid).mp alive)),
        fun open_ => (group tid).mpr (uncut.mpr (((observer i q row.attempt).1 tid).symm.trans open_))⟩,
      origin_snoc.mpr boot,launch⟩
  · intro tid t child found live engine dead
    exact held.parked tid t child (task tid ▸ found) live (image tid ▸ engine) (fun alive => dead ((group tid).mpr alive))
  · intro i q run joint row b req weights loaded boot launch
    have prior := sameRow.mp row
    obtain ⟨past,solo,walk,current⟩ := held.walk prior (origin_snoc.mp boot) launch
    exact ⟨past,solo,walk,fun curr => next prior ((sameCurrent prior.attempt).mp curr) (current ((sameCurrent prior.attempt).mp curr))⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay
