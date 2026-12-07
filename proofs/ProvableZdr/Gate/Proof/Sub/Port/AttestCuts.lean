import ProvableZdr.Gate.Proof.AttestBufferCuts

namespace ProvableZdr.Gate.Proof.Sub.Port
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls Contracts.Wire CallSetup X86 X86Proofs X86.UserProcess
open ProvableZdr.Gate.Proof

/-- ATTEST machine-cut assembly, taking the encoder and getrandom destination facts as premises. -/
theorem attest_cuts_of_premises (coverage : GateTransferCoverage)
    (machine : Receive.ReachedMachineInv) (issued : SavedEntryIssue)
    (census : AttestSiteSteps MachineInv) (phase : AttestReturnPhase MachineInv)
    /- Adapter: `attest_header_of_operands`. -/
    (encoder : ∀ {h s w i target events}, Invariant installed h s w → Control.selected s →
      s.RIP = 0x402eb8 → Engine.step P s (.run i) = .next target events →
      memLoad s.external 0x447a60 64 = 143 ∧ s.regValue .rbx = 0x44e040)
    /- Adapter: `attest_draw_buffer_of_table`. -/
    (buffer : ∀ {h s w d u es c}, AttestReturnEdge MachineInv h s w d u es c → c.nr = 318 →
      0x408000 ≤ c.args.arg1.toNat ∧
        c.args.arg1.toNat + (Getrandom.Arguments.decode c.args).count ≤ 0x554728) :
    AttestReturnCuts MachineInv :=
  attest_cuts_of_operands coverage machine issued census phase encoder buffer

end ProvableZdr.Gate.Proof.Sub.Port
