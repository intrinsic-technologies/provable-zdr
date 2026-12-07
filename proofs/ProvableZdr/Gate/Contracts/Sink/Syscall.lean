import ProvableZdr.Gate.Proof.AttemptDrain
import LinuxUserProofs.Instructions.Syscall
import LinuxUserProofs.Lift.Engine
import ProvableZdr.Gate.Img.Link
import X86Proofs.Lift.Sections

namespace ProvableZdr.Gate.Contracts.Sink
open X86 X86Proofs X86.UserProcess LinuxUser LinuxUser.Machine LinuxUserProofs ProvableZdr.Spec ProvableZdr.Spec.Gate


/-- SYSCALL instructions in the four measured wrappers reachable before wait4. -/
def preWaitSyscalls : List (BitVec 64) := [0x400232, 0x400270, 0x400295, 0x400349]

theorem pre_wait_syscall_code {pc : BitVec 64} (site : pc ∈ preWaitSyscalls) :
    ∀ x ∈ codeRange pc [0x0f, 0x05], x ∈ Img.code := by
  simp only [preWaitSyscalls, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl
  · exact X86Proofs.Lift.codeRange_sub_section (s := Img.textSection) (.head _) 0x232 2
      (by decide +kernel) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
  · exact X86Proofs.Lift.codeRange_sub_section (s := Img.textSection) (.head _) 0x270 2
      (by decide +kernel) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
  · exact X86Proofs.Lift.codeRange_sub_section (s := Img.textSection) (.head _) 0x295 2
      (by decide +kernel) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
  · exact X86Proofs.Lift.codeRange_sub_section (s := Img.textSection) (.head _) 0x349 2
      (by decide +kernel) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

end ProvableZdr.Gate.Contracts.Sink
