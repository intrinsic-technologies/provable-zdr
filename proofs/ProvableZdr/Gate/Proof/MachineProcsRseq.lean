import ProvableZdr.Gate.Proof.MachineProcsRows

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Marking a task for a return-to-user refresh keeps both restartable-sequence checks. -/
theorem Facts.schedule_refresh {k : KernelData} {child tid t} (old : Facts k child)
    (found : k.task? tid = some t) (phase : Task.Phase)
    (kind : phaseKind phase = phaseKind t.phase)
    (calls : phase.syscallEntry? = none ∨ phase.syscallEntry? = t.phase.syscallEntry?) :
    Facts (k.setTask tid {Rseq.scheduleRefresh t with phase := phase}) child := by
  obtain ⟨_,flagOk⟩ := row_rseq old.tasks found
  apply old.setTask_view found
  · unfold rowView Rseq.scheduleRefresh
    simp only [kind,flagOk]
    cases t.rseq <;> rfl
  · exact calls

end ProvableZdr.Gate.Proof.Procs
