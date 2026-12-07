import ProvableZdr.Gate.Proof.Invariant
import LinuxUserProofs.Instructions.Syscall
import LinuxUserProofs.Lift.Engine

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs

private theorem attestation_syscall_bytes {pc : BitVec 64} (site : pc = 0x4000f6) :
    ∀ x ∈ codeRange pc [0x0f,0x05], x ∈ Img.code := by
  subst pc
  exact X86Proofs.Lift.codeRange_sub_section (s := Img.textSection) (sections := Img.sections)
    (by simp [Img.sections]) 0xf6 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl

/-- The selected PID 1 executes the actual 0F 05 in the release ioctl wrapper.
Both instruction fetch and the syscall setup come from reached machine control. -/
theorem attestation_syscall_entry {h s w} (inv : Invariant installed h s w) (active : gateUser s)
    (site : s.RIP = 0x4000f6) (i : StepInputs) :
    ∃ task, s.external.task? pid1 = some task ∧
      Engine.step P s (.run i) = .next (Syscall.pending s pid1 task i.bits) [] := by
  have machine := inv.endpoint.refined.machine
  have lo : 0x400000 ≤ s.RIP.toNat := by rw [site]; decide
  have hi : s.RIP.toNat < 0x407000 := by rw [site]; decide
  have single : s.RIP.toNat ∉ ReleasePC.repeatString := by rw [site]; decide
  have ready := (machine.gateAt active lo hi).ready single i
  have setup := machine.syscall active
  obtain ⟨ref,_,_⟩ := machine.user active
  have actual := TaskAt.lookup ref.toTaskAt
  have code := machine.fetch active (attestation_syscall_bytes site)
  have ⟨fetch,low⟩ := codeAt_of_codeIn code (by decide) (by decide)
  have user : ∀ ph : Task.Phase, ph.isUser = true → ph = .user := by
    intro ph hu
    cases ph <;> first | rfl | contradiction
  exact ⟨ref.task, actual, Syscall.engineStep_syscall s pid1 ref.task i active.1 actual
    (user _ ref.user)
    ref.spacePresent ready setup.lstar setup.sce fetch low⟩

end ProvableZdr.Gate.Contracts.Wire
