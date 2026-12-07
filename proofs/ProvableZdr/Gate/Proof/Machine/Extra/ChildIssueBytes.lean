import ProvableZdr.Gate.Contracts.Attempt.Private
import ProvableZdr.Gate.Contracts.SyscallSites.Pending
import LinuxUserProofs.VM.Agrees

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs

/-- The measured SYSCALL bytes at a wrapper come from the child's own
mapping of the gate text. -/
theorem wrapper_code {s : KernelState} {tid} (site : SyscallSites.Site) (ref : KernelData.UserExecution s.external tid)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (atPc : s.RIP.toNat = site.row.syscall) :
    CodeAt s.external s.RIP [0x0f,0x05] ∧ s.RIP.toNat + 2 ≤ LinuxUserProofs.Memory.userLimit := by
  have hit : s.RIP = BitVec.ofNat 64 site.row.syscall := by
    apply BitVec.toNat_inj.mp
    exact atPc.trans (by cases site <;> rfl)
  have code : CodeIn Img.code s := VM.codeIn_of_space ref.selected ((Option.some_get ref.present).symm) rfl image
  have fetch := code.mono ((privconst% ProvableZdr.Gate.Contracts.SyscallSites.Pending
    ProvableZdr.Gate.Proof.SyscallSites.syscall_code) site)
  rw [← hit] at fetch
  exact codeAt_of_codeIn fetch (by decide) (by decide)

end ProvableZdr.Gate.Proof.Extra.ChildTrack
