import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser

/-- PID 1's blocked read cannot be a scalar or vectored write to a pipe. -/
theorem pid1_read_not_pipe_write {h s} (stop : KernelStop h s) :
    ∀ t e w, s.external.task? pid1 = some t → t.phase = .blocked e w →
      (Engine.syscallNumber e.context).toNat = 0 →
      (∀ f b n d, w ≠ .pipeWrite f b n d) ∧ (∀ f bs n d, w ≠ .pipeWritev f bs n d) := by
  intro t e w found phase read
  have args := stop.pid1WaitArgs found phase
  constructor <;> rintro f b n d rfl <;> simp_all [ParentWaitArgs]

end ProvableZdr.Gate.Proof.Extra.KernelStop
