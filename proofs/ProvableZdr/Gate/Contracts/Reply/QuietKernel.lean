import ProvableZdr.Gate.Contracts.Wire.PacketKernel
import ProvableZdr.Gate.Contracts.Cleanup.TimerPacket
import ProvableZdr.Gate.Contracts.Cleanup.Wake
import ProvableZdr.Gate.Proof.ReplyCut
import ProvableZdr.Gate.Contracts.Attempt.Private
import LinuxUserProofs.VM.Reply

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs Wire

/-- After an accepted release-clock expiry the kernel updates the clock and
parks the same parent with zero in its actual saved return context. -/
theorem release_sleep_kernel {h s w d u es answers task entry timer} (inv : Invariant installed h s w)
    (decision : d = .resume pid1 answers) (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.sleep timer)) (off : s.external.current ≠ some pid1)
    (ran : Engine.step P s d = .next u es) :
    ∃ time, u.external = ({s.external with time} : KernelData).setTask pid1
      {task with phase := .parked (entry.complete 0)} ∧ es = [] := by
  subst d
  obtain ⟨sec,ns,time,rfl,fits,sample,expired⟩ := Cleanup.pid1_sleep_resume_packet inv.endpoint.noKvm
    found blocked off (inv.endpoint.pid1Quiet.not_pending found) ran
  obtain ⟨kernel,empty⟩ :=
    (privconst% ProvableZdr.Gate.Contracts.Cleanup.Wake ProvableZdr.Gate.Proof.Cleanup.expiry_transition)
      inv.endpoint.noKvm found blocked off fits sample expired ran
  refine ⟨time,kernel.trans ?_,empty⟩
  exact setTask_setTask_of_present (k := {s.external with time}) found _ _

end ProvableZdr.Gate.Contracts.Reply
