import ProvableZdr.Gate.Contracts.Wire.AttestTranscript
import ProvableZdr.Gate.Contracts.Wire.AttestDispatcherReply
import ProvableZdr.Gate.Contracts.Wire.AttestIoctlRefresh
import ProvableZdr.Gate.Contracts.Wire.AttestTextCopy
import ProvableZdr.Gate.Contracts.Wire.AttestIoctlCopies
import ProvableZdr.Gate.Contracts.Wire.AttestDispatch
import LinuxUserProofs.VM.SyscallCommon
import ProvableZdr.Gate.Contracts.Wire.AttestRawSetup

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.Bridge CryptoBridge X86Proofs Standards.SECG.ECC

/-- Instruction occurrences in the successful encoder epilogue, wrapper
and initial pending interval. The length slot and session register are read
at the entry to block 90 before that block reuses the slot for the header. -/
inductive AttestIoctlHistory : List Edge → KernelState → Prop where
  | reached {pre middle tail : List Edge} {load lea : Edge} {i j setupW words start setup}
      {h s entry u body t issue v issued delay r w} :
    Invariant installed ((pre ++ load :: middle) ++ lea :: tail) words setupW →
    Control.selected load.before → load.before.RIP = 0x402eb8 → load.decision = .run i →
    memLoad load.before.external 0x447a60 64 = 143 → load.before.regValue .rbx = 0x44e040 →
    (∀ z ∈ middle, ∀ x, z.decision ≠ .run x) →
    Control.selected lea.before → lea.before.RIP = 0x402ec0 → lea.decision = .run j →
    (∀ z ∈ tail, ∀ x, z.decision ≠ .run x) →
    AttestGateSpan 0x402ec8 [0x402eec] ((pre ++ load :: middle) ++ lea :: tail) words start setup → setup.RIP = 0x402eec →
    AttestUnwritten 0x447a50 32 start setup ((h ++ ⟨s,.run entry,u,[]⟩ :: body) ++ ⟨t,.run issue,v,issued⟩ :: delay) r →
    AttestGateSpan 0x402eec [0x4000f6] start setup (h ++ ⟨s,.run entry,u,[]⟩ :: body) t →
    Invariant installed ((h ++ ⟨s,.run entry,u,[]⟩ :: body) ++ ⟨t,.run issue,v,issued⟩ :: delay) r w → Control.selected s → s.RIP = 0x402efc → Ordinary pid1 s entry u →
    (∀ e ∈ body, parentInstruction e ≠ some 0x4000f6) → t.RIP = 0x4000f6 →
    (∀ e ∈ delay, ∀ a, e.decision ≠ .reply a) → AttestIoctlHistory ((h ++ ⟨s,.run entry,u,[]⟩ :: body) ++ ⟨t,.run issue,v,issued⟩ :: delay) r

theorem AttestIoctlHistory.pending {h s} (trace : AttestIoctlHistory h s) :
    ∃ c : KernelData.PendingSyscall s.external pid1,
      s.external.pendingSyscall? pid1 = some c ∧ Engine.syscallNumber c.entry.context = 16 ∧
      (Engine.syscallArguments c.entry.context).arg2.setWidth 32 = 0xc0200a00 ∧
      (Engine.syscallArguments c.entry.context).arg3 = 0x447a50 ∧
      ∀ j : Fin 32, Control.gateByte s (0x447a50+j.val) = some attestRawHeader[j.val]! := by
  cases trace with
  | reached setupInv live loadPC loadRun cursor session gap leaLive leaPC leaRun endGap stores next kept args
      inv active pc call first ip reply =>
    obtain ⟨ptr,len,buf⟩ := ioctl_header_inputs setupInv live loadPC loadRun cursor session gap leaLive leaPC leaRun endGap
    obtain ⟨c,pending,nr,_,cmd,addr,raw,_⟩ := ioctl_at_dispatcher_reply inv stores next ptr len buf kept args
      active pc call first ip reply
    exact ⟨c,pending,nr,cmd,addr,raw⟩

end ProvableZdr.Gate.Contracts.Wire
