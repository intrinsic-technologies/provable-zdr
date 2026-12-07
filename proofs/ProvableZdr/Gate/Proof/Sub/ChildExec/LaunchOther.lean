import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Supply
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.StartO1
import ProvableZdr.Gate.Proof.Sub.MTruncate.LaunchOrigin
import ProvableZdr.Gate.Proof.Crypto.LateCallProofs
import ProvableZdr.Gate.Proof.Sub.ChildExec.GateChildWrite
import ProvableZdr.Gate.Proof.Sub.ChildExec.FreshProjection
import ProvableZdr.Gate.Proof.Sub.ChildExec.ExecNoEmission
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.Assembly
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.ChildArmWired
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.WaitSite
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.SleepSiteClosed
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentFrames
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PostForkCalls
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.LaunchOtherWired
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketSite

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser
open Sub.ExecIsolation Sub.PhaseWindows Sub.ChildAssembly

private theorem starting : Sub.Pid1OpenSites.Launch.LaunchStarting := by
  intro h s w inv on pc
  let p := Pid1Entries.mainStackPremises
  exact Sub.Pid1OpenSites.Launch.launchStarting_ofK
    Sub.MTruncate.ReqEntry.launchReqEntryArrival (fun inv => Sub.Kept.parts_of_inv inv)
    p.coverage p.onlyStart p.replyFrame p.resumeFrame p.liveFrames p.retAligned p.visibleKept p.machine
    Crypto.aesGcmCertificate Crypto.LateCalls.gcmOpen inv on pc

/-- At an emitting launch edge, the child-side handler, retry, past drain and exec cases
follow from the reached history. The verified preparation window covers PID 1 through its first clock sample. -/
theorem launchOther_of_postFork (socketClose : Extra.KernelStop.Pid1SocketFiles.LastSocketCloseBeforeFork)
    (parent : ChildEmitKeepsPid1) (fresh : ParkedPid1.FreshProjectionDrain)
    (post : Sub.Pid1OpenSites.Launch.PostForkCalls)
    (h : List Edge) (s : KernelState) (w : Cursor) (d : Decision)
    (inv : Invariant installed h s w) (net : NetworkDecision d = false)
    (gate : engineTurn s d = false) (site : gateSite h s d = .launch)
    (covered : ¬GateCase.Covered h s d) : GatePost .launch h s w d := by
  have held : Sub.ChildFit.Pid1HoldsSockets := fun src => Extra.KernelStop.pid1HoldsSockets_of_site socketClose src
  let p := Pid1Entries.mainStackPremises
  have clean : Sub.HandlerWalks.PrepareHeaderFresh := Sub.Pid1OpenSites.Launch.launchFresh_ofK
    Sub.MTruncate.ReqEntry.launchReqEntryArrival (fun inv => Sub.Kept.parts_of_inv inv)
    p.coverage p.onlyStart p.replyFrame p.resumeFrame p.liveFrames p.retAligned p.visibleKept p.machine
    Crypto.aesGcmCertificate Crypto.LateCalls.gcmOpen
  apply launch_other_of_prepare _ starting clean post h s w d inv net gate site covered
  exact launch_child_edges (gate_child_handlers held) (gate_child_resume held) gateChildMarker
    (gate_child_arrival gateChildMarker parent (childEmitAttempts_of_exact gateChildMarker childEmitNoExec fresh))


open Sub.Pid1OpenSites.Launch

end ProvableZdr.Gate.Proof.Sub.ChildExec
