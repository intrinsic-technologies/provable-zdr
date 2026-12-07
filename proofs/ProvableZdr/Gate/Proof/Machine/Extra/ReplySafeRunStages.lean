import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExitAdvance

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExitGroup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Procs Procs.ExitGroupCall

private def stagePass (tid : Tid) (due : Task.ExitWork → Bool) (_ : PUnit) : SysM (ForInStep PUnit) := do
  let k := (← get).kernel
  if let some work := (k.task? tid).bind Task.exitWork then
    if due work then
      setKernel {k with current := some tid}
      let _ ← Exit.advance work (some false)
  pure (.yield ⟨⟩)

private theorem passTotal {c : Context} {tid child} (due : Task.ExitWork → Bool)
    (off : tid ≠ pid1) (ready : StageReady tid child c.kernel) :
    ∃ last, (stagePass tid due ⟨⟩).run c = .ok (.yield ⟨⟩,last) ∧ StageReady tid child last.kernel := by
  cases ready with
  | removed gone =>
    exact ⟨c,by simp [stagePass,StateT.run_bind,StateT.run_get,gone]; rfl,.removed gone⟩
  | @live a tables task work row phase robust store wait =>
    have ew : task.exitWork = some work := by simp [Task.exitWork,phase]
    by_cases needed : due work = true
    · have f := a.handler.facts.select (t := tid) (target := task) row
        (fun _ _ h => by rw [phase] at h; cases h) (fun h => by rw [phase] at h; cases h) (by rw [phase]; rfl)
      let picked := {c with kernel := {c.kernel with current := some tid}}
      have pickedActive : Active child picked.kernel := a.selection (some tid) f
      obtain ⟨last,advanced,next⟩ := advanceStage (c := picked) pickedActive
        (tables.frame rfl rfl rfl rfl) off rfl row phase robust store wait
      refine ⟨last,?_,next⟩
      simp only [stagePass,StateT.run_bind,StateT.run_get,pure_bind,row,Option.bind_some,ew,needed,ite_true]
      change (do let _ ← Exit.advance work (some false); pure (ForInStep.yield PUnit.unit) : SysM _).run picked = _
      rw [StateT.run_bind,advanced]; rfl
    · refine ⟨c,?_,.live a tables row phase robust store wait⟩
      simp [stagePass,StateT.run_bind,StateT.run_get,row,ew,needed]; rfl

/-- The full stage loop succeeds even when later passes see a task already
retired by the notification pass. -/
theorem runStagesTotal {c : Context} {tid child} (stages : List Task.ExitStage)
    (off : tid ≠ pid1) (ready : StageReady tid child c.kernel) :
    ∃ last, (Exit.runStages tid stages (some false)).run c = .ok ((),last) := by
  have loop (checks : List (Task.ExitWork → Bool)) {ctx : Context} (st : StageReady tid child ctx.kernel) :
      ∃ last, (forIn checks PUnit.unit (stagePass tid)).run ctx = .ok (PUnit.unit,last) := by
    induction checks generalizing ctx with
    | nil => exact ⟨ctx,rfl⟩
    | cons test more ih =>
      obtain ⟨mid,first,next⟩ := passTotal test off st
      obtain ⟨last,rest⟩ := ih next
      refine ⟨last,?_⟩
      rw [List.forIn_cons,StateT.run_bind,first]
      exact rest
  let entering (w : Task.ExitWork) := w.childTidStore.isSome || !w.pfExiting
  let checks := [entering,entering] ++ stages.map fun s (w : Task.ExitWork) => w.stage == s
  obtain ⟨last,finished⟩ := loop checks ready
  refine ⟨last,?_⟩
  change (do let _ ← forIn checks PUnit.unit (stagePass tid); pure () : SysM Unit).run c = _
  rw [StateT.run_bind,finished]; rfl

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExitGroup
