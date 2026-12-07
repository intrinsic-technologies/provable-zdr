import ProvableZdr.Gate.Proof.Sub.MTruncate.ForkSetup
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ForkWords
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunAgreement
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinalSrc
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill

namespace ProvableZdr.Gate.Proof.InvariantExtra
open Spec Spec.Gate LinuxUser

variable {h : List Edge} {s : KernelState} {w : Cursor}

/-- At the fork, the pipe words and their distinct identities follow from
descriptor agreement at each archived allocation and close. -/
theorem forkSetup_of_source (inv : Invariant installed h s w) (src : SourceFacts h s) :
    Extra.ForkSetupAt s := by
  apply Sub.MTruncate.forkSetup_of _ inv src
  exact Sub.Pid1FdSources.forkWords_of_agreement
    (fun before facts => Sub.Pid1Table.ledgerAgrees_of_history before facts.prefixMachine)
    (Sub.Kept.SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill) inv src

end ProvableZdr.Gate.Proof.InvariantExtra
