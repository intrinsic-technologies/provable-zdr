import ProvableZdr.Gate.Proof.Machine.Cut.AesServing
import ProvableZdr.Gate.Proof.Machine.Cut.Target
import ProvableZdr.Gate.Proof.Machine.Cut.PauseSub
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ServingWipe
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.LoadCrypto
import ProvableZdr.Gate.Proof.Sub.SealSite.ServingCut
import ProvableZdr.Gate.Proof.Sub.SealSite.FrameWriteClosed
import ProvableZdr.Gate.Proof.Sub.Pid1Sites.InitialRecord
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateTable
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.BootByte

/-! # Cut sources and the terminal pause guard -/

namespace ProvableZdr.Gate.Proof.Cut
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- The cut sources and the terminal pause guard on a quiet accepted edge.
The measured cleanup return proves the pause guard. The LOAD outcome and the two
serving cuts come from their measured rows. The boot ledger supplies the initial
record phase and session. The child-join and attestation records supply the frame write. -/
theorem cuts_rest_pause {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (target : MachineInv u) (step : Engine.step P s d = .next u es)
    (quiet : NoEmission h s d u es) (cuts : MachineCuts installed h s w) :
    (TerminalPauseContext u → TerminalPauseGuard installed (h ++ [Edge.mk s d u es]) u) ∧
    CutSources := by
  have initial : InitialRecordAt := Sub.Pid1Sites.initialRecordAt_of
    (fun prior site => (prior.sourceFacts.extra.bootLedger site).phaseSession)
    Sub.Pid1Sites.bootSiteAtRecord (fun prior sel pc => Pid1Entries.State.bootTag_of
      (Pid1Entries.State.stateStep_of_spill_all Pid1Prov.outputSpill) prior sel pc)
  exact ⟨terminalPause_arrival pauseSubGuard inv mi target step quiet, initial,
    Receive.load_outcome Pid1Entries.loadEntry_holds Pid1Entries.loadCrypto_closed,
    Sub.SealSite.frameWriteSource,
    fun prior _ selected pc => Pid1Entries.Serving.launchServing_holds prior selected pc,
    @Sub.SealSite.sealServing⟩

end ProvableZdr.Gate.Proof.Cut
