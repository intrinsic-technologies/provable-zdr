import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentReplySites
import ProvableZdr.Gate.Proof.Machine.Extra.ForkBirth

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs
open ProvableZdr.Gate.Contracts.Attempt (requestStep_def modifyAttempt_active modifyAttempt_get modifyAttempt_pos)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep

/-- Modify the active row using only its own projection fields. -/
private theorem modifyActive {a : Monitor} {i q f} (open_ : ActiveOpen a)
    (act : a.active = some i) (row : a.attempts[i]? = some q)
    (child : (f q).child = q.child) (pipes : (f q).pipes = q.pipes)
    (start : (f q).beginAt = q.beginAt) (finish : (f q).finishAt = q.finishAt) :
    Rows a (ModifyAttempt a f) := by
  refine ⟨modifyAttempt_pos a f,?_,?_,?_⟩
  · intro j t live new
    rw [modifyAttempt_active,act] at live
    cases Option.some.inj live
    rw [modifyAttempt_get,ite_eq_left act,row,Option.map_some] at new
    cases new; exact finish.trans (open_ i q act row)
  · intro j t old
    rw [modifyAttempt_get]
    by_cases same : a.active = some j
    · cases Option.some.inj (act.symm.trans same)
      cases Option.some.inj (row.symm.trans old)
      exact ⟨_,by simp [act,row],child,pipes,start,.inl finish⟩
    · exact ⟨_,by simp [same,old],RowKeep.refl _ _⟩
  · intro j t absent new
    rw [modifyAttempt_get] at new; split at new <;> simp_all

private theorem failedRequest {a : Monitor} {i q e c n} (open_ : ActiveOpen a)
    (active : a.active = some i) (row : a.attempts[i]? = some q)
    (prep : c.nr = 57 ∨ c.nr = 293) (negative : n < 0) :
    Rows a (RequestStep a q e c n) := by
  rcases prep with fork | pipe
  · rw [requestStep_def]
    simp only [fork,Id.run,pure,Int.not_lt.mpr (Int.le_of_lt negative),ite_false]
    repeat' split
    all_goals first | exact Rows.refl open_ | skip
    all_goals
      apply Rows.feed'
      apply modifyActive open_ active row
      all_goals first | rfl | (simp_all; done)
  · rw [requestStep_def]
    simp only [pipe,Id.run,pure,negative,ite_true]
    repeat' split
    all_goals first | exact Rows.refl open_ | (apply rows_modify open_; exact fun _ => ⟨rfl,rfl,rfl,rfl⟩)

theorem failedPrepRows {a : Monitor} {e : Edge} {c : Call} {n : Int} (open_ : ActiveOpen a)
    (seen : e.call = some c) (number : c.nr = 57 ∨ c.nr = 293)
    (result : c.result = some n) (negative : n < 0) : Rows a (observe installed a e) := by
  apply observeRowsOfRequest a e open_
  intro b i q call value rows active atQ hit _ returned
  cases Option.some.inj (seen.symm.trans hit)
  cases Option.some.inj (result.symm.trans returned)
  exact rows.trans (failedRequest rows.2.1 active atQ number negative)

/-- Pipe creation and syscall completion cannot add a task to the table. -/
theorem pipeReplyAlone {h s u answers es} (src : SourceFacts h s)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 293)
    (alone : ∀ tid, tid ≠ pid1 → s.external.task? tid = none)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ∀ tid, tid ≠ pid1 → u.external.task? tid = none := by
  obtain ⟨r,ran,finish⟩ := Contracts.Attempt.reply_exec pending
    (src.machine.seccomp _ _ (Option.get_mem call.present)) step
  obtain ⟨⟨_,ready,noRestore⟩,_⟩ := KernelFrame.handlerKept src.machine pending ran
  have rows := (KernelFrame.completion ready noRestore finish).child
  rw [nr] at ran
  have frame := (SetterFrame.PipeCreate.dispatch ran).1
  intro tid other
  cases after : u.external.task? tid with
  | none => rfl
  | some t =>
    obtain ⟨mid,atMid,_⟩ := rows.tasks tid t after
    have same := frame.tasks tid
    rw [atMid,alone tid other] at same
    contradiction

/-- A failed fork creates no new task. The pipe2 handler preserves the domain
of the task table on every return. -/
private theorem failedAlone {h s w answers u es c n} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (selected : s.external.current = some pid1)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (prep : c.nr = 57 ∨ c.nr = 293)
    (result : c.result = some n) (negative : n < 0)
    (alone : ∀ tid, tid ≠ pid1 → s.external.task? tid = none)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ∀ tid, tid ≠ pid1 → u.external.task? tid = none := by
  obtain ⟨call,c',pending,hit,_,number⟩ := observedParentReply src.machine selected step
  cases Option.some.inj (seen.symm.trans hit)
  rcases prep with fork | pipe
  · have nr : Engine.syscallNumber call.entry.context = 57 := BitVec.eq_of_toNat_eq (number.symm.trans fork)
    obtain ⟨v,last,returned,raw,got,_,after⟩ := ChildTrack.fork_return_rows inv src.machine pending nr step
    have eq := congrArg Call.result (Option.some.inj (seen.symm.trans got))
    have sign : v.toInt ≤ 0 := by rw [result] at eq; cases Option.some.inj eq; omega
    have kernel := fork_nonpositive_keeps_kernel call.selected sign raw
    intro tid other
    rw [after,task?_setTask,ite_eq_right (Ne.symm other),kernel]
    exact alone tid other
  · exact pipeReplyAlone src pending (BitVec.eq_of_toNat_eq (number.symm.trans pipe)) alone step

theorem failedPrepStep {h s w answers u es c n} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (selected : s.external.current = some pid1)
    (noExec : ∀ t, executed ⟨s,.reply answers,u,es⟩ t = false)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (prep : c.nr = 57 ∨ c.nr = 293)
    (result : c.result = some n) (negative : n < 0)
    (alone : ∀ tid, tid ≠ pid1 → s.external.task? tid = none)
    (step : Engine.step P s (.reply answers) = .next u es) :
    EngineReplay (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  let e : Edge := ⟨s,.reply answers,u,es⟩
  have parent : c.tid = pid1 := Option.some.inj ((call_actor seen).symm.trans selected)
  have absent := failedAlone inv src selected seen prep result negative alone step
  obtain ⟨_,facts⟩ := Fields.Procs.step_reply inv src.machine step
  have windows := Launch.strictWindowInv_monAt installed h
    (fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk))
  apply retainedRowsStepWith (e := e) inv src.extra.replay
    (failedPrepRows (fun i q act row => (windows.win.open_iff i q row).mpr act) seen prep result negative)
  · intro tid out
    rw [outstandingChild_snoc] at out
    unfold childAfter at out
    rw [seen] at out
    rcases prep with nr | nr <;> simpa [parent,nr,result,Int.not_lt.mpr (Int.le_of_lt negative)] using out
  · intro tid t i other found; rw [absent tid other] at found; contradiction
  · intro tid t other found; rw [absent tid other] at found; contradiction
  · intro tid other _ win
    apply ignoredCut win _ (noDeliveryOfAbsent (alone tid other))
    change Option.any _ _ = false
    rw [seen]
    rcases prep with nr | nr <;> simp [nr]
  · exact noExec
  · intro tid t other found; rw [absent tid other] at found; contradiction
  · intro tid lo picked
    cases selected_actor (show actor s (.reply answers) = some pid1 from selected) picked
    exact (Nat.lt_irrefl 1 lo).elim
  · intro i q run joint b req weights loaded past solo rec cur launch walk source
    have other : run.tid ≠ pid1 := fun eq => (Nat.ne_of_gt launch.2.1.child.1) (congrArg Tid.val eq)
    have skip : ChildSink.selected run.tid e = false := by
      cases picked : ChildSink.selected run.tid e with
      | false => rfl
      | true => exact (other (selected_actor (show actor s (.reply answers) = some pid1 from selected) picked)).elim
    have same : appendSelected run e = run := by simp [appendSelected,skip]
    rw [same]
    exact ⟨past,solo,walk,absentSource (absent run.tid other) facts.noNotification⟩

/-- Only nonnegative fork and pipe2 returns remain in replay's preparation case. -/
def SuccessfulParentPreparation : Prop :=
  ∀ {h s w answers u es c n}, Invariant installed h s w → SourceFacts h s →
    s.external.current = some pid1 → (∀ t, executed ⟨s,.reply answers,u,es⟩ t = false) →
    (Edge.mk s (.reply answers) u es).call = some c → (c.nr = 57 ∨ c.nr = 293) →
    (∀ tid, tid ≠ pid1 → s.external.task? tid = none) → c.result = some n → 0 ≤ n →
    Engine.step P s (.reply answers) = .next u es → EngineReplay (h ++ [⟨s,.reply answers,u,es⟩]) u

theorem parentPreparationOf (success : SuccessfulParentPreparation) : ParentPreparation := by
  intro h s w answers u es c inv src selected noExec seen prep alone step
  obtain ⟨call,c',pending,hit,_,number⟩ := observedParentReply src.machine selected step
  cases Option.some.inj (seen.symm.trans hit)
  have returned : ∃ n, c.result = some n := by
    rcases prep with fork | pipe
    · have nr : Engine.syscallNumber call.entry.context = 57 := BitVec.eq_of_toNat_eq (number.symm.trans fork)
      obtain ⟨v,_,_,_,got,_⟩ := ChildTrack.fork_return_rows inv src.machine pending nr step
      exact ⟨_,congrArg Call.result (Option.some.inj (seen.symm.trans got))⟩
    · have nr : Engine.syscallNumber call.entry.context = 293 := BitVec.eq_of_toNat_eq (number.symm.trans pipe)
      obtain ⟨r,ran,done_⟩ := Contracts.Attempt.reply_exec pending
        (src.machine.seccomp _ _ (Option.get_mem call.present)) step
      have calm := (Fields.Pid1.replyHandler inv src.machine call pending ran).1.quiet
      have quiet : (r.kernel.task? pid1).all (fun t => !t.signalPending) := by
        cases found : r.kernel.task? pid1 with
        | none => rfl
        | some t => simp [calm.not_pending found]
      obtain ⟨_,v,out⟩ := SetterFrame.PipeCreate.dispatch (nr ▸ ran)
      have got := reply_quiet_call_result (answers := answers) pending out quiet done_
      exact ⟨_,congrArg Call.result (Option.some.inj (seen.symm.trans got))⟩
  obtain ⟨n,result⟩ := returned
  by_cases negative : n < 0
  · exact failedPrepStep inv src selected noExec seen prep result negative alone step
  · exact success inv src selected noExec seen prep alone result (Int.le_of_not_gt negative) step

end ProvableZdr.Gate.Proof.Extra.EngineReplay
