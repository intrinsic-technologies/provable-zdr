import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.RepRoom
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinalSrc
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill

/-! # The three PID-1 pipe allocation sites from the descriptor frame -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser Sub.Pid1OpenSites

theorem pid1Pipe2Site_of_agreement (agree : SourceAgreement) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (number : Engine.syscallNumber call.entry.context = 293) :
    Pid1SlotHeld s 0 ∧ Pid1SlotHeld s 1 ∧
      ∃ a b : Nat, 2 ≤ a ∧ a < b ∧ b ≤ 7 ∧ Pid1SlotFree s a ∧ Pid1SlotFree s b :=
  PipeSlots.pid1Pipe2Site_of_agreement agree (launchEntryRoom_of_agreement agree
    (Sub.Kept.SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill) Pid1Prov.outputSpill) inv src call number

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
