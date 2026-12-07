import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

namespace ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
open Spec Spec.Gate LinuxUser

/-- The task-phase premise of the child exec setup frames. -/
theorem childPhases {h s w t} {task : Task} (inv : Invariant installed h s w)
    (_child : t ≠ pid1) (row : s.external.task? t = some task) :
    (∀ trap, task.phase ≠ .trapped trap) ∧ (task.phase = .user → s.external.current = some t) :=
  let phases := of_source inv inv.sourceFacts
  ⟨phases.untrapped t task row, phases.user t task row⟩

end ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
