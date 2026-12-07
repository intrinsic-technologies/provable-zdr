import ProvableZdr.Gate.Census.Rows.F4011a0P03
import ProvableZdr.Gate.Census.Prov.DrawSteps
import ProvableZdr.Gate.Proof.AttestSiteRows
import ProvableZdr.Gate.Contracts.CallSetup.ScalarCopyGuard
import ProvableZdr.Gate.Contracts.Receive.AttestDrawInterval

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess CallSetup Receive Census

theorem retry_branch {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x401dba) (step : Engine.step P s (.run i) = .next u es) :
    u.RIP = (if (StatusFlags.ofRFLAGS s.RFLAGS).ZF then 0x401dc0 else 0x401450) := by
  obtain ⟨_, _, _, next⟩ := jumpForm_step_exact (.jcc32 5 0xfffff690) m active
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  change u.RIP = (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS)
    then (JumpForm.jcc32 5 0xfffff690).target s.RIP else s.RIP.add 6) at next
  rw [next, pc]
  cases flag : (StatusFlags.ofRFLAGS s.RFLAGS).ZF <;> simp [condHolds, flag] <;> rfl

end ProvableZdr.Gate.Proof.Pid1Prov
