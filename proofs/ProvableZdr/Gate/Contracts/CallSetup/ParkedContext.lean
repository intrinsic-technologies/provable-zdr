import ProvableZdr.Gate.Contracts.CallSetup.UserReturnContext
import ProvableZdr.Gate.Contracts.CallSetup.FrameSwitch

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A switch back to the parked parent restores its entire saved context,
including when the parent's registered rseq area needs a refresh. -/
theorem parked_parent_context {h s w u es incoming saved} (inv : Invariant installed h s w)
    (toTask : s.external.task? pid1 = some incoming) (parked : incoming.phase = .parked saved)
    (groupLives : (s.external.process? incoming.process).bind (·.groupExit) = none)
    (step : Engine.step P s (.schedule pid1) = .next u es) :
    Control.selected u ∧ Control.scrubContext u = Control.scrubContext s := by
  let resumed (k : KernelData) : KernelState := {saved.installUser s with
    external := ({k with current := some pid1} : KernelData).setTask pid1 {incoming with phase := .user}}
  have finish (k) (delivered : Engine.deliverSignals P (resumed k) pid1 [] = .next u es) :
      Control.selected u ∧ Control.scrubContext u = Control.scrubContext s := by
    have found : (resumed k).external.task? pid1 = some {incoming with phase := .user} := by
      simp [resumed,task?_setTask]
    have before : incoming.signalPending = false := inv.endpoint.pid1Quiet.not_pending toTask
    have quiet : ({incoming with phase := .user} : Task).signalPending = false := before
    have refresh : Rseq.onUserReturn pid1 (.next (resumed k) []) = .next u es := by
      simp only [Engine.deliverSignals,found,quiet,Bool.false_eq_true,ite_false] at delivered
      exact delivered
    obtain ⟨tid,phases,registers⟩ := user_return_context refresh
    have chosen : u.external.current = some pid1 := tid
    have phase : (u.external.task? pid1).map Task.phase = some .user := by
      rw [phases,found]; rfl
    obtain ⟨task,lookup,ph⟩ := Option.map_eq_some_iff.mp phase
    have active : Control.selected u := ⟨chosen,by simp [lookup,ph,Task.Phase.isUser]⟩
    refine ⟨active,?_⟩
    rw [Control.activeContext active.1 active.2,registers]
    change some saved = Control.scrubContext s
    simp [Control.scrubContext,toTask,parked,pure,bind,Option.bind]
  obtain ⟨ref,atTarget,eq⟩ := taskAt?_of_task? toTask
  have noWork : incoming.exitWork = none := by simp [Task.exitWork,parked]
  have sched : Engine.schedule P s pid1 = .next u es := by
    simp only [Engine.step] at step
    split at step <;> first | contradiction | exact step
  cases current : s.external.current with
  | none =>
    apply finish s.external
    simp [Engine.schedule,Id.run,atTarget,eq,parked,groupLives,noWork,current] at sched
    exact sched
  | some fromTid =>
    by_cases self : fromTid = pid1
    · subst fromTid
      simp [Engine.schedule,Id.run,atTarget,eq,parked,current] at sched
    cases lookup : s.external.task? fromTid with
    | none => simp [Engine.schedule,Id.run,atTarget,eq,parked,groupLives,current,self,lookup] at sched
    | some outgoing =>
      cases phase : outgoing.phase with
      | user =>
        apply finish (s.external.setTask fromTid {Rseq.scheduleRefresh outgoing with phase := .parked (Machine.ThreadContext.capture s)})
        exact parked_switch_delivery self current lookup phase toTask parked groupLives step
      | _ =>
        all_goals simp [Engine.schedule,Id.run,atTarget,eq,parked,groupLives,noWork,current,self,lookup,phase] at sched
        all_goals exact finish s.external sched

end ProvableZdr.Gate.Proof.CallSetup
