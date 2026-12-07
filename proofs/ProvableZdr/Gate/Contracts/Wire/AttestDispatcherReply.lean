import ProvableZdr.Gate.Contracts.Wire.AttestIoctlOperands
import ProvableZdr.Gate.Contracts.Wire.AttestIoctlPending
import ProvableZdr.Gate.Contracts.Wire.AttestRawStores

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.Bridge X86Proofs

/-- Assemble the pending context and the raw-header read from the measured
caller, four stores, register setup, and first pending interval on one trace. -/
theorem ioctl_at_dispatcher_reply {start setup h s i u body t j v issued delay r w h₀ s₀}
    (inv : Invariant installed ((h ++ ⟨s,.run i,u,[]⟩ :: body) ++ ⟨t,.run j,v,issued⟩ :: delay) r w)
    (stored : AttestGateSpan 0x402ec8 [0x402eec] h₀ s₀ start setup)
    (setupPC : setup.RIP = 0x402eec)
    (request : s₀.regValue .rcx = 0x447bb0) (length : s₀.regValue .rax = 143)
    (buffer : s₀.regValue .rbx = 0x44e040)
    (kept : AttestUnwritten 0x447a50 32 start setup
      ((h ++ ⟨s,.run i,u,[]⟩ :: body) ++ ⟨t,.run j,v,issued⟩ :: delay) r)
    (args : AttestGateSpan 0x402eec [0x4000f6] start setup (h ++ ⟨s,.run i,u,[]⟩ :: body) t)
    (active : Control.selected s) (pc : s.RIP = 0x402efc) (call : Ordinary pid1 s i u)
    (firstIssue : ∀ e ∈ body, Proof.CallSetup.parentInstruction e ≠ some 0x4000f6)
    (ip : t.RIP = 0x4000f6) (firstReply : ∀ e ∈ delay, ∀ a, e.decision ≠ .reply a) :
    ∃ c : KernelData.PendingSyscall r.external pid1,
      r.external.pendingSyscall? pid1 = some c ∧ Engine.syscallNumber c.entry.context = 16 ∧
      (Engine.syscallArguments c.entry.context).arg1 = memLoad setup.external 0x447a98 64 ∧
      (Engine.syscallArguments c.entry.context).arg2.setWidth 32 = 0xc0200a00 ∧
      (Engine.syscallArguments c.entry.context).arg3 = 0x447a50 ∧
      (∀ k : Fin 32, Control.gateByte r (0x447a50+k.val) = some (attestRawHeader[k.val]!)) ∧
      (∀ rest cpu, (readUserBytes 0x447a50 Nsm.rawSize).run ⟨r.external,.ok :: rest,[],some [],cpu⟩ =
        .ok (some attestRawHeader,⟨r.external,rest,[],some [],cpu⟩)) := by
  obtain ⟨c,pending,nr,_,_,fd,cmd,ptr,_⟩ := ioctl_pending_at_reply inv active pc call firstIssue ip firstReply
  obtain ⟨descriptor,address,command⟩ := ioctl_wrapper_operands args ip
  have raw := ioctl_raw_header_of_stores stored setupPC request length buffer kept
  exact ⟨c,pending,nr,fd.trans descriptor,congrArg (BitVec.setWidth 32) (cmd.trans command),
    ptr.trans address,raw,ioctl_raw_header_read inv c.selected raw⟩

end ProvableZdr.Gate.Contracts.Wire
