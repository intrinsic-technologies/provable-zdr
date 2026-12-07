import ProvableZdr.Gate.Proof.Sub.ExecIsolation.LaunchOther
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.EffectStep
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WriteKept
import ProvableZdr.Gate.Proof.Machine.Cut.Arrival
import ProvableZdr.Gate.Contracts.Descriptors.Pipes

/-! # `launchChild.other` with the parent's calls supplied

`LaunchParentCalls` (`LaunchOther.lean`) is the statement of
`Launch.ParentCalls`, so `Launch.parentCalls` discharges it. The prepare walk supplies pre-clock calls from launch starting and header freshness.
The child edges and the post-fork calls are supplied by their respective proofs. -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs.EngineProjection

theorem launchParentCalls_of (pre : Sub.Pid1OpenSites.Launch.PreClockCalls)
    (post : Sub.Pid1OpenSites.Launch.PostForkCalls) : LaunchParentCalls :=
  Sub.Pid1OpenSites.Launch.parentCalls pre post

theorem launch_other_of (child : LaunchChildEdges) (pre : Sub.Pid1OpenSites.Launch.PreClockCalls)
    (post : Sub.Pid1OpenSites.Launch.PostForkCalls)
    (h : List Edge) (s : KernelState) (w : Cursor) (d : Decision)
    (inv : Invariant installed h s w) (net : NetworkDecision d = false)
    (gate : engineTurn s d = false) (site : gateSite h s d = .launch)
    (covered : ¬GateCase.Covered h s d) : GatePost .launch h s w d :=
  launch_other child (launchParentCalls_of pre post) h s w d inv net gate site covered

/-- The prepare walk supplies the parent calls before the clock sample. -/
theorem launch_other_of_prepare (child : LaunchChildEdges)
    (starting : Sub.Pid1OpenSites.Launch.LaunchStarting) (fresh : Sub.HandlerWalks.PrepareHeaderFresh)
    (post : Sub.Pid1OpenSites.Launch.PostForkCalls)
    (h : List Edge) (s : KernelState) (w : Cursor) (d : Decision)
    (inv : Invariant installed h s w) (net : NetworkDecision d = false)
    (gate : engineTurn s d = false) (site : gateSite h s d = .launch)
    (covered : ¬GateCase.Covered h s d) : GatePost .launch h s w d :=
  launch_other_of child (Sub.HandlerWalks.preClockCalls_of_live (fun inv => inv.sourceFacts)
    (fun _ inv mi step => Cut.lowPagesClear_arrival inv mi step) @machineInv_step starting fresh
    @openPipeLive) post h s w d inv net gate site covered

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
