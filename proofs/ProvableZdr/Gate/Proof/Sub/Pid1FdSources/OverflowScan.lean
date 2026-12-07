import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunAgreement
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeTeardown
import ProvableZdr.Gate.Proof.Sub.MTruncate.OverflowCleanupSource
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinalSrc
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine Sub.Pid1OpenSites
theorem noPipesAfterScan_of_history : Sub.MTruncate.NoPipesAfterScan := by
  intro h s w i u es inv src run _ exited
  have included : ∀ x ∈ Sub.MTruncate.OverflowScan.scanEnds, x ∈ Scan.Program.exits := by decide
  exact PipeLifetime.noPipesAfterScan_of_agreement
    (fun prior facts => Sub.Pid1Table.ledgerAgrees_of_history prior facts.prefixMachine)
    (Sub.Kept.SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill)
    inv src exited.2.1 run (included _ exited.2.2.2)

/-- Every overflow cleanup entry follows a completed scan, with the descriptor table
reconstructed from the history at each scan exit and each subsequent reply. -/
theorem cleanupEntryNoPipes : QuietPid1.CleanupEntryNoPipes :=
  Sub.MTruncate.cleanupEntryNoPipes_of_scan_history noPipesAfterScan_of_history

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
