import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume
import ProvableZdr.Gate.Proof.Machine.ProcessWaitScan
import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- A wait4 retry can leave the task blocked only on the same child selector and addresses. -/
def ChildRetryPhase (wait : Wait) (phase : Task.Phase) : Prop :=
  (∃ ctx, phase = .parked ctx) ∨ (∃ e code, phase = .interrupted e code) ∨
    ∃ e, phase = .blocked e wait

private theorem memory_current {k u : KernelData} (frame : Procs.MemoryFrame k u) :
    u.current = k.current := by cases frame; rfl

private theorem wait_recorded_return {k mid u committed : KernelData} {target addr usage val es entry}
    (cur : mid.current = some pid1)
    (rec : Resume.Recorded (.child target addr usage) entry mid (.returns val) committed)
    (released : (let final := {committed with current := Resume.restoredSelection k committed (.returns val)}
      final.releaseOpenFilesChecked ((Wait.child target addr usage).releaseOrder final.openFileHeld)) = .ok (u,es))
    {t} (row : u.task? pid1 = some t) : ChildRetryPhase (.child target addr usage) t.phase := by
  cases rec with
  | returns tid old _ chosen _ =>
    cases Option.some.inj (cur.symm.trans chosen)
    cases released
    change (mid.setTask pid1 _).task? pid1 = some t at row
    rw [task?_setTask, ite_eq_left rfl] at row
    cases row
    unfold Resume.returnedTask
    dsimp only
    split
    · exact .inr (.inl ⟨_,_,rfl⟩)
    · exact .inl ⟨_,rfl⟩

theorem wait4_retry_phase {g u t entry target addr usage}
    (trace : Resume.RetryTrace g u pid1 t entry (.child target addr usage))
    {next} (row : u.task? pid1 = some next) : ChildRetryPhase (.child target addr usage) next.phase := by
  cases trace with
  | @intro body c mid out committed es chosen start acted rec released =>
    have cur : c.kernel.current = some pid1 := start ▸ rfl
    cases chosen with
    | signal selected => cases selected
    | interrupt selected =>
      cases selected
      cases acted
      exact wait_recorded_return cur rec released row
    | retry selected =>
      cases selected
      cases Procs.WaitCall.scan acted with
      | unchanged _ same => exact wait_recorded_return (same ▸ cur) rec released row
      | reaped _ _ _ _ _ _ _ _ _ copies =>
        have selected : mid.kernel.current = some pid1 := by
          exact (memory_current copies).trans cur
        exact wait_recorded_return selected rec released row
      | parked blockRun =>
        obtain ⟨rfl,id,old,en,active,_,_,changed⟩ := Contracts.Attempt.block_run_frame blockRun
        cases Option.some.inj (cur.symm.trans active)
        cases rec
        cases released
        change mid.kernel.task? pid1 = some next at row
        rw [changed,task?_setTask,ite_eq_left rfl] at row
        cases row
        exact .inr (.inr ⟨_,rfl⟩)

/-- At an accepted resume, stack growth and the final driver release preserve the task row. -/
theorem wait4_resume_phase {s u answers es task entry target addr usage}
    (mi : MachineInv s) (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.child target addr usage))
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    {t} (row : u.external.task? pid1 = some t) : ChildRetryPhase (.child target addr usage) t.phase := by
  obtain ⟨_,_,_,_,_,_,after,was,phase,_,trace,_⟩ := (KernelFrame.resume mi step).trace
  cases Option.some.inj (was.symm.trans found)
  cases phase.symm.trans blocked
  apply wait4_retry_phase trace
  simpa only [KernelData.task?,after.tasks] using row

end ProvableZdr.Gate.Proof.Extra.KernelStop
