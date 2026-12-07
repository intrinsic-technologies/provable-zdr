import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay
import ProvableZdr.Gate.Contracts.Wire.ActiveAttempt
import ProvableZdr.Gate.Contracts.Attempt.Derive

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser

theorem Recorded.channels {h i q run joint} (r : Recorded h i q run joint) :
    q.child = some run.tid ∧ q.pipes[0]? = some run.source ∧ q.pipes[1]? = some run.sink := by
  have projected := r.projection
  unfold childProjection at projected
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at projected
  obtain ⟨tid,child,source,input,sink,output,rest⟩ := projected
  generalize kept : List.dropWhile _ _ = edges at rest
  cases edges with
  | nil =>
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at rest
    obtain ⟨_,_,rfl⟩ := rest
    exact ⟨child,input,output⟩
  | cons exec tail =>
    obtain rfl := Option.some.inj rest
    exact ⟨child,input,output⟩

/-- Before any observed exec or installation of inode 4, neither a recorded walk nor a
live non-init engine can exist. This applies to prefixes ending anywhere in gate setup. -/
theorem beforeExec {h s} (reached : Reached installed h s)
    (noCommit : ∀ e ∈ h, ∀ tid, executed e tid = false)
    (noInstall : ∀ e ∈ h, ∀ tid, tid ≠ pid1 → childExecutable e.before tid ≠ some 4 →
      childExecutable e.after tid ≠ some 4) : EngineReplay h s := by
  refine ⟨?_,?_,?_⟩
  · intro tid t child _ _ engine
    obtain ⟨pre,e,tail,split,_,_,before,after,_⟩ := ChildFds.engine_image_cut reached child engine
    exact (noInstall e (by simp [split]) tid child before after).elim
  · intro tid t child _ _ engine
    obtain ⟨pre,e,tail,split,_,_,before,after,_⟩ := ChildFds.engine_image_cut reached child engine
    exact (noInstall e (by simp [split]) tid child before after).elim
  · intro i q run joint rec
    obtain ⟨exec,hit,executedHere,_⟩ := exec_of_projection rec.projection rec.started
    rw [noCommit exec (List.mem_of_getElem? hit) run.tid] at executedHere
    contradiction

theorem origin_snoc {h : List Edge} {e : Edge} {b} :
    Origin (h ++ [e]) e.after b ↔ Origin h e.before b := by
  cases h <;> rfl

/-- An attempt whose finish position precedes the new edge has exactly the same observation
interval. Its last selected edge may be older than the parent's drain and wait. -/
theorem projection_closed {h : List Edge} {e : Edge} {q : Attempt} {n : Nat}
    (finishAt : q.finishAt = some n) (before : n < h.length) :
    childProjection (history (h ++ [e])) q = childProjection (history h) q := by
  have same : attemptEdges (history (h ++ [e])) q = attemptEdges (history h) q := by
    simp only [attemptEdges,finishAt,Option.getD_some,List.take_append_of_le_length before]
  simp only [childProjection,same]

/-- Recover the exact old walk when an already closed attempt occurs in both monitor tables. -/
theorem walkClosed {h : List Edge} {e : Edge} {i q run joint b req weights loaded n}
    (held : EngineReplay h e.before) (prior : (monAt installed h).attempts[i]? = some q)
    (recorded : Recorded (h ++ [e]) i q run joint) (finished : q.finishAt = some n)
    (before : n < h.length) (origin : Origin (h ++ [e]) e.after b)
    (launch : runqLaunch gateElf b req weights run loaded) :
    ∃ past solo, ProjectionPrefix run joint loaded run.steps past solo ∧
      (Current (h ++ [e]) i q run.tid → NextSource run past e.after solo) := by
  obtain ⟨past,solo,walk,_⟩ := held.walk
    ⟨prior,(projection_closed finished before).symm.trans recorded.projection,recorded.started⟩
    (origin_snoc.mp origin) launch
  refine ⟨past,solo,walk,?_⟩
  intro current
  have open_ := Contracts.Wire.active_attempt_unfinished installed (history (h ++ [e])) current.1 recorded.attempt
  rw [finished] at open_
  contradiction

open Contracts.Attempt in
/-- The observer stores the first delivery cut. Appending more edges preserves its value. -/
theorem cut_append {tid : Tid} {window : List Edge} (suffix : List Edge) {cut : List Edge}
    (found : deadlinePrefix tid window = some cut) : deadlinePrefix tid (window ++ suffix) = some cut := by
  rw [deadlinePrefix_split, Option.map_eq_some_iff] at found
  obtain ⟨part,rest,rfl⟩ := found
  have hit := Option.isSome_of_eq_some rest
  have nonempty := cutRest_some_ne hit
  have short : (beforeKill tid window).length < window.length := by
    apply Nat.lt_of_not_ge
    exact fun le => nonempty (List.drop_eq_nil_iff.mpr le)
  have before : beforeKill tid (window ++ suffix) = beforeKill tid window := takeWhile_append_of_lt suffix short
  rw [deadlinePrefix_split,before,drop_append_of_le suffix (Nat.le_of_lt short),
    cutRest_append suffix (cutRest_some_short hit),rest]
  rfl

/-- Wait and cleanup may change the active attempt after delivery. Its TID, stdio pipe
observations, and the first delivery cut suffice to keep exactly the same child run. -/
theorem projection_after_delivery {tr tr' : Trace} {q q' : Attempt} {tid cut tail}
    (child : q.child = some tid) (child' : q'.child = some tid)
    (input : q'.pipes[0]? = q.pipes[0]?) (output : q'.pipes[1]? = q.pipes[1]?)
    (longer : attemptEdges tr' q' = attemptEdges tr q ++ tail)
    (found : deadlinePrefix tid (attemptEdges tr q) = some cut) :
    childProjection tr' q' = childProjection tr q := by
  simp only [childProjection,child,child',input,output,Option.bind_eq_bind,Option.bind_some,
    longer,cut_append tail found,found,Option.getD_some]

/-- The last retained edge at delivery continues to supply output after later teardown,
including any parent drain before the terminal observation. -/
theorem walkAfterDelivery {h : List Edge} {e : Edge} {i q q' run joint b req weights loaded cut tail}
    (held : EngineReplay h e.before) (old : Recorded h i q run joint)
    (child : q.child = some run.tid) (child' : q'.child = some run.tid)
    (input : q'.pipes[0]? = q.pipes[0]?) (output : q'.pipes[1]? = q.pipes[1]?)
    (longer : attemptEdges (history (h ++ [e])) q' = attemptEdges (history h) q ++ tail)
    (found : deadlinePrefix run.tid (attemptEdges (history h) q) = some cut)
    (index : (monAt installed (h ++ [e])).attempts[i]? = some q')
    (origin : Origin (h ++ [e]) e.after b) (launch : runqLaunch gateElf b req weights run loaded) :
    Recorded (h ++ [e]) i q' run joint ∧ ∃ past solo,
      ProjectionPrefix run joint loaded run.steps past solo ∧
      (Current (h ++ [e]) i q' run.tid → NextSource run past e.after solo) := by
  have now := projection_after_delivery child child' input output longer found
  obtain ⟨past,solo,walk,_⟩ := held.walk old (origin_snoc.mp origin) launch
  refine ⟨⟨index,now.trans old.projection,old.started⟩,past,solo,walk,?_⟩
  intro current
  have cut' := current.2.2
  rw [longer,cut_append tail found] at cut'
  contradiction

/-- While the attempt is open, the absolute start index is the only bound on its window. -/
theorem window_snoc {h : List Edge} {e : Edge} {q q' : Attempt}
    (old : q.finishAt = none) (next : q'.finishAt = none)
    (same : q'.beginAt = q.beginAt) (started : q.beginAt < h.length) :
    attemptEdges (history (h ++ [e])) q' = attemptEdges (history h) q ++ [e] := by
  simp only [attemptEdges,old,next,same,Option.getD_none]
  rw [List.take_of_length_le (by omega),List.take_of_length_le (by omega)]
  exact Contracts.Attempt.drop_append_of_le _ (by omega)

open Contracts.Attempt

set_option quotPrecheck false in
local notation "Delivery" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.deliveredKill

private theorem cutRest_value {tid rest part} (hit : cutRest tid rest = some part) :
    part = rest.takeWhile (fun e => !Delivery tid e) := by
  unfold cutRest at hit
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := hit
  rfl

private theorem firstDelivery {tid rest part} {e : Edge} (old : cutRest tid rest = none)
    (hit : cutRest tid (rest ++ [e]) = some part) : part = rest := by
  rcases takeWhile_short_or_all (fun x => !Delivery tid x) rest with short | all
  · rw [cutRest_append [e] short,old] at hit
    contradiction
  · have short := cutRest_some_short (Option.isSome_of_eq_some hit)
    have value := cutRest_value hit
    rw [takeWhile_append_of_all [e] all] at value short
    cases atEdge : (!Delivery tid e) <;> simp_all

/-- If this edge first makes a delivery visible, the saved window is exactly the one
before the edge. Any work on the delivery edge is outside the retained run. -/
theorem firstCut {tid window cut} {e : Edge} (old : deadlinePrefix tid window = none)
    (hit : deadlinePrefix tid (window ++ [e]) = some cut) : cut = window := by
  rw [deadlinePrefix_split,Option.map_eq_none_iff] at old
  rw [deadlinePrefix_split,Option.map_eq_some_iff] at hit
  obtain ⟨part,done_,rfl⟩ := hit
  rcases takeWhile_short_or_all _ window with short | all
  · have same : beforeKill tid (window ++ [e]) = beforeKill tid window := takeWhile_append_of_lt [e] short
    have bound : (beforeKill tid window).length ≤ window.length := Nat.le_of_lt short
    rw [same,drop_append_of_le [e] bound] at done_
    rw [same,firstDelivery old done_]
    simp only [beforeKill,List.takeWhile_eq_take_findIdx_not,List.length_take_of_le (List.findIdx_le_length ..),
      List.take_append_drop]
  · have extended : beforeKill tid (window ++ [e]) = window ++ beforeKill tid [e] :=
      takeWhile_append_of_all [e] all
    rw [extended,List.length_append,drop_length_add_append] at done_
    have nonempty := cutRest_some_ne (Option.isSome_of_eq_some done_)
    have len : (beforeKill tid [e]).length = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro positive
      exact nonempty (List.drop_eq_nil_iff.mpr positive)
    have nil := List.length_eq_zero_iff.mp len
    rw [nil] at done_ extended
    simp only [List.length_nil,List.drop_zero,List.append_nil] at done_ extended
    have value := firstDelivery (rest := []) (e := e) (by rfl : cutRest tid [] = none) done_
    simp [extended,value]

/-- The delivery edge itself freezes the prefix already held at its source. This applies
even when the delivery decision would otherwise have selected the engine. -/
theorem walkFirstDelivery {h : List Edge} {e : Edge} {i q q' run joint b req weights loaded cut}
    (held : EngineReplay h e.before) (prior : Recorded h i q run joint)
    (index : (monAt installed (h ++ [e])).attempts[i]? = some q')
    (child : q.child = some run.tid) (child' : q'.child = some run.tid)
    (input : q'.pipes[0]? = q.pipes[0]?) (output : q'.pipes[1]? = q.pipes[1]?)
    (window : attemptEdges (history (h ++ [e])) q' = attemptEdges (history h) q ++ [e])
    (old : deadlinePrefix run.tid (attemptEdges (history h) q) = none)
    (delivered : deadlinePrefix run.tid (attemptEdges (history (h ++ [e])) q') = some cut)
    (origin : Origin (h ++ [e]) e.after b) (launch : runqLaunch gateElf b req weights run loaded) :
    Recorded (h ++ [e]) i q' run joint ∧ ∃ past solo,
      ProjectionPrefix run joint loaded run.steps past solo ∧
      (Current (h ++ [e]) i q' run.tid → NextSource run past e.after solo) := by
  have value := firstCut old (window ▸ delivered)
  have projected : childProjection (history (h ++ [e])) q' = childProjection (history h) q := by
    have before := prior.projection
    simp only [childProjection,child,child',input,output,Option.bind_eq_bind,Option.bind_some,
      delivered,old,Option.getD_none,Option.getD_some,value] at before ⊢
    generalize kept : List.dropWhile _ _ = steps at before ⊢
    cases steps with
    | cons => rfl
    | nil =>
      obtain ⟨_,_,second⟩ := Option.bind_eq_some_iff.mp before
      obtain ⟨_,_,impossible⟩ := Option.bind_eq_some_iff.mp second
      exact nomatch (show (none : Option ChildRun) = some run from impossible)
  obtain ⟨past,solo,walk,_⟩ := held.walk prior (origin_snoc.mp origin) launch
  refine ⟨⟨index,projected.trans prior.projection,prior.started⟩,past,solo,walk,?_⟩
  intro cur
  rw [cur.2.2] at delivered
  contradiction

/-- The observer can keep an old row, record its first deadline delivery, or extend the
window beyond a delivery already recorded. The child's execution is fixed in all three. -/
inductive FrozenWindow (h : List Edge) (e : Edge) (i : Nat) (q : Attempt) (run : ChildRun) (joint : KernelState) : Prop
  | closed {n} (prior : (monAt installed h).attempts[i]? = some q) (finished : q.finishAt = some n)
      (inPast : n < h.length)
  | delivered {old cut suffix} (prior : Recorded h i old run joint)
      (child : old.child = some run.tid) (child' : q.child = some run.tid)
      (input : q.pipes[0]? = old.pipes[0]?) (output : q.pipes[1]? = old.pipes[1]?)
      (window : attemptEdges (history (h ++ [e])) q = attemptEdges (history h) old ++ suffix)
      (found : deadlinePrefix run.tid (attemptEdges (history h) old) = some cut)
  | first {old cut} (prior : Recorded h i old run joint)
      (child : old.child = some run.tid) (child' : q.child = some run.tid)
      (input : q.pipes[0]? = old.pipes[0]?) (output : q.pipes[1]? = old.pipes[1]?)
      (window : attemptEdges (history (h ++ [e])) q = attemptEdges (history h) old ++ [e])
      (priorCut : deadlinePrefix run.tid (attemptEdges (history h) old) = none)
      (found : deadlinePrefix run.tid (attemptEdges (history (h ++ [e])) q) = some cut)

theorem frozenWalk {h : List Edge} {e : Edge} {i q run joint b req weights loaded}
    (held : EngineReplay h e.before) (recorded : Recorded (h ++ [e]) i q run joint)
    (origin : Origin (h ++ [e]) e.after b) (launch : runqLaunch gateElf b req weights run loaded)
    (frozen : FrozenWindow h e i q run joint) :
    ∃ past solo, ProjectionPrefix run joint loaded run.steps past solo ∧
      (Current (h ++ [e]) i q run.tid → NextSource run past e.after solo) := by
  cases frozen with
  | closed row ended before => exact walkClosed held row recorded ended before origin launch
  | delivered old a b c d span found =>
    exact (walkAfterDelivery held old a b c d span found recorded.attempt origin launch).2
  | first old a b c d span earlier found =>
    exact (walkFirstDelivery held old recorded.attempt a b c d span earlier found origin launch).2

/-- The per-edge simulation supplies live locations and the changing attempt. Rows archived
at a finish or delivery and prefixes preceding every exec are discharged here. -/
theorem stepFromCurrent {h s d u es} (held : EngineReplay h s) (reached : Reached installed h s)
    (accepted : Engine.step P s d = .next u es)
    (changing : let e := Edge.mk s d u es
      let next := h ++ [e]
      (∃ x ∈ next, ∃ tid, executed x tid = true ∨
        (tid ≠ pid1 ∧ childExecutable x.before tid ≠ some 4 ∧ childExecutable x.after tid = some 4)) →
      (∀ tid t, tid ≠ pid1 → u.external.task? tid = some t → t.exitWork = none →
        childExecutable u tid = some 4 →
        (∃ i q run joint b req weights loaded, run.tid = tid ∧ Recorded next i q run joint ∧
          (monAt installed next).active = some i ∧ outstandingChild next = some tid ∧
          (Unkilled u tid ↔ deadlinePrefix tid (attemptEdges (history next) q) = none) ∧
          Origin next u b ∧ runqLaunch gateElf b req weights run loaded) ∧
        (¬ Unkilled u tid → ∃ ctx, t.phase = .parked ctx)) ∧
      (∀ {i q run joint}, Recorded next i q run joint → ¬ FrozenWindow h e i q run joint →
        ∀ {b req weights loaded}, Origin next u b → runqLaunch gateElf b req weights run loaded →
          ∃ past solo, ProjectionPrefix run joint loaded run.steps past solo ∧
            (Current next i q run.tid → NextSource run past u solo))) :
    EngineReplay (h ++ [⟨s,d,u,es⟩]) u := by
  classical
  let e := Edge.mk s d u es
  let next := h ++ [e]
  by_cases observed : ∃ x ∈ next, ∃ tid, executed x tid = true ∨
      (tid ≠ pid1 ∧ childExecutable x.before tid ≠ some 4 ∧ childExecutable x.after tid = some 4)
  · obtain ⟨location,walk⟩ := changing observed
    refine ⟨fun tid t child found live engine => (location tid t child found live engine).1,
      fun tid t child found live engine => (location tid t child found live engine).2,?_⟩
    intro i q run joint rec b req weights loaded origin launch
    by_cases fixed : FrozenWindow h e i q run joint
    · exact frozenWalk held rec origin launch fixed
    · exact walk rec fixed origin launch
  · apply beforeExec (reached.snoc accepted)
    · intro x member tid
      cases hit : executed x tid with
      | false => rfl
      | true => exact (observed ⟨x,member,tid,.inl hit⟩).elim
    · intro x member tid child before after
      exact observed ⟨x,member,tid,.inr ⟨child,before,after⟩⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay
