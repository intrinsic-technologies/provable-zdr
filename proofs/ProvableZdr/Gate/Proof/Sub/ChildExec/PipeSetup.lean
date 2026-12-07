import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SetupClosed
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.ChildArmWired
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentFrames
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.OutputToClock
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkSlotLive
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.SlotWindow
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.StartO1
import ProvableZdr.Gate.Proof.Sub.MTruncate.LaunchOrigin
import ProvableZdr.Gate.Proof.Crypto.LateCallProofs
import ProvableZdr.Gate.Proof.Machine.Quiet.SealedAfterInduction
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealRows
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.CatalogFull

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser
open Sub.Pid1OpenSites.Launch

/-- The live child's parent is in the measured launch region, with no prepare call pending. -/
theorem pid1SetupSite : Sub.ExecIsolation.SetupFrames.Pid1SetupSite := by
  intro pre fork past e tid p j w birth walk inv resumed _ _ _
  exact Sub.ChildReadEnds.setupSiteLaunch Sub.ChildReadEnds.ForkSlot.cleanupNonzeroBranch
    birth walk inv inv.sourceFacts resumed

end ProvableZdr.Gate.Proof.Sub.ChildExec
