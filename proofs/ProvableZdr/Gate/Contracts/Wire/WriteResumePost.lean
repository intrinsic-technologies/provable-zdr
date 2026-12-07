import ProvableZdr.Gate.Contracts.Wire.WriteFirstPost
import ProvableZdr.Gate.Contracts.Reply.MeasuredWrite
import ProvableZdr.Gate.Contracts.Wire.ReadyResumeWait
import ProvableZdr.Gate.Contracts.Wire.ReadResumeStep

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- The descriptor table still holds the blocked session writer's open file.
The wait itself also holds it until the completing resume parks the task. -/
def WriteWaitDescriptorRetained : Prop :=
  ∀ {h s w answers u es c pre issued old ch f next b j task entry it},
    Invariant installed h s w → MachineInv s →
    PendingSend installed h ⟨s,.resume pid1 answers,u,es⟩ c w pre issued old ch f next b j →
    s.external.task? pid1 = some task → task.phase = .blocked entry (.socket (.vsock (.send it))) →
    DescriptorRetains s.external it.file

theorem writeWaitDescriptorRetained_of_fds : WriteWaitDescriptorRetained := by
  intro h s w answers u es c pre issued old ch f next b j task entry it _inv mi _pending found blocked
  obtain retained := mi.fds.blockedSession found (.inr blocked)
  simpa only [Pid1DescriptorRetains, DescriptorRetains] using retained

end ProvableZdr.Gate.Contracts.Wire
