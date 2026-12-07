import ProvableZdr.Gate.Contracts.Cleanup.RetryBranch

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Selecting the parked init task installs its saved registers even if the
outgoing task needs a restartable-sequence notification. An accepted refresh
can change kernel data while leaving the installed registers intact. -/
theorem pid1_schedule_parked {h s w u events task ctx} (inv : Invariant installed h s w)
    (found : s.external.task? pid1 = some task) (parked : task.phase = .parked ctx)
    (step : Engine.step P s (.schedule pid1) = .next u events) :
    Machine.ThreadContext.capture u = ctx ∧ events = [] := by
  obtain ⟨t,ht,process,exitWork,_⟩ := inv.endpoint.pid1Process.task
  cases Option.some.inj (ht.symm.trans found)
  obtain ⟨g,hg,noExit,_⟩ := inv.endpoint.pid1Process.group
  have group : (s.external.process? task.process).bind (·.groupExit) = none := by rw [process,hg]; exact noExit
  have quiet := inv.endpoint.pid1Quiet.not_pending ht
  have run : Engine.schedule P s pid1 = .next u events := by
    change (if (s.external.current.isNone && s.external.notifyingChild.isSome) = true then
      Step.Result.reject else Engine.schedule P s pid1) = _ at step
    split at step <;> first | contradiction | exact step
  unfold Engine.schedule at run
  simp only [Id.run] at run
  split at run <;> try contradiction
  rename_i ref _
  have which : ref.task = task := Option.some.inj ((TaskAt.lookup ref).symm.trans ht)
  simp only [which,parked] at run
  by_cases current : s.external.current = some pid1
  · simp [current] at run
  have off : (s.external.current == some pid1) = false := beq_eq_false_iff_ne.mpr current
  simp only [off,Bool.false_eq_true,↓reduceIte,group,show ((Task.Phase.parked ctx) == .exec) = false from rfl,
    Bool.false_and,pure_bind] at run
  have done (k : KernelData) (next : Engine.deliverSignals P {ctx.installUser s with
      external := ({k with current := some pid1} : KernelData).setTask pid1 {task with phase := .user}}
      pid1 [] = .next u events) : Machine.ThreadContext.capture u = ctx ∧ events = [] := by
    simp only [Engine.deliverSignals,task?_setTask,↓reduceIte] at next
    change (Rseq.onUserReturn pid1 (if task.signalPending then _ else .next _ [])) = _ at next
    rw [quiet] at next
    simp only [Bool.false_eq_true,↓reduceIte,Rseq.onUserReturn] at next
    split at next
    · rename_i err _
      cases err <;> simp [Step.Result.ofStop] at next
    · cases next
      exact ⟨rfl,rfl⟩
  cases cur : s.external.current with
  | none => apply done s.external; simpa [cur,exitWork,Pure.pure] using run
  | some who =>
    cases lookup : s.external.task? who with
    | none => simp [cur,lookup,Pure.pure] at run
    | some old =>
      cases oldPhase : old.phase <;> simp only [cur,lookup,oldPhase] at run
      all_goals first
        | contradiction
        | exact done _ (by simpa [exitWork,Pure.pure] using run)
        | (split at run <;> try contradiction
           split at run <;> try contradiction
           split at run <;> try contradiction
           exact done _ (by simpa [exitWork,Pure.pure] using run))

end ProvableZdr.Gate.Proof.Cleanup
