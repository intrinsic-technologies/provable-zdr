import ProvableZdr.Gate.Contracts.Receive.AttestRawHeaderHistory
import ProvableZdr.Gate.Proof.AttestHandlerCuts
import ProvableZdr.Gate.Proof.AttestReturnFrame

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls Contracts.Wire CallSetup X86 X86Proofs X86.UserProcess

/-- At the source of an actual ATTEST submission, recover the marked
load and its continuation to the ioctl. A caller need only establish
the two register/memory values at the recovered instruction. -/
theorem attest_return_header_cut (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    (issued : SavedEntryIssue) {h s w d u es c} (edge : AttestReturnEdge MachineInv h s w d u es c)
    (nr : c.nr = 16) :
    ∃ pre load tail, h = pre ++ load :: tail ∧ parentInstruction load = some 0x402eb8 ∧
      (memLoad load.before.external 0x447a60 64 = 143 → load.before.regValue .rbx = 0x44e040 →
        AttestIoctlHistory h s) := by
  obtain ⟨⟨answers,rfl⟩,_⟩ := attest_ioctl_completion issued machine edge nr
  obtain ⟨p,pending,num,_,_⟩ := Contracts.Attempt.call_reply rfl edge.call
  have pid := attest_actor edge.site c.tid (call_actor edge.call)
  revert p pending num
  rw [pid]
  intro p pending num _
  exact Receive.attest_pending_ioctl_header coverage machine issued edge.inv p pending (BitVec.toNat_inj.mp (num.symm.trans nr))

/-- The program values at the length load and the destination of the draw
are sufficient for all the machine cuts on both ATTEST returns. -/
theorem attest_cuts_of_operands (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    (issued : SavedEntryIssue) (census : AttestSiteSteps MachineInv) (phase : AttestReturnPhase MachineInv)
    (encoder : ∀ {h s w i target events}, Invariant installed h s w → Control.selected s → s.RIP = 0x402eb8 →
      Engine.step P s (.run i) = .next target events →
      memLoad s.external 0x447a60 64 = 143 ∧ s.regValue .rbx = 0x44e040)
    (buffer : ∀ {h s w d u es c}, AttestReturnEdge MachineInv h s w d u es c → c.nr = 318 →
      0x408000 ≤ c.args.arg1.toNat ∧ c.args.arg1.toNat + (Getrandom.Arguments.decode c.args).count ≤ 0x554728) :
    AttestReturnCuts MachineInv := by
  have header {h s w d u es c} (edge : AttestReturnEdge MachineInv h s w d u es c) (nr : c.nr = 16) :
      AttestIoctlHistory h s := by
    obtain ⟨pre,load,tail,cut,mark,recover⟩ := attest_return_header_cut coverage machine issued edge nr
    obtain ⟨v,src⟩ := edge.inv.prefix pre.length load (by simp [cut])
    have snap : Invariant installed pre load.before v := by simpa [cut] using src
    obtain ⟨i,choice,active,pc⟩ := parentInstruction_source mark
    obtain ⟨step,_⟩ := last_segment (e := load) (cut ▸ edge.inv.reached)
    obtain ⟨len,ptr⟩ := encoder snap active pc (choice ▸ step)
    exact recover len ptr
  apply attest_cuts_of_header issued census phase @header
  intro h s w d u es c edge nr
  exact (attest_return_frame issued edge (header edge) (buffer edge)).low

end ProvableZdr.Gate.Proof
