import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.WiredSrc
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkSlotLive
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.Pid1HoldsSockets
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.ExecPath
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.SeedReadFacts
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.LiveProcessor
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.EngineUserReady
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.ParentPendingCalls
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.ParentCloseSleepWait
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.AdvanceParentEngineRun
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.EngineReplyPair
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.EngineReplyFiles
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.ExitGroupWalk
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.ExitStageUnpaid
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.EngineRunEnabled
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.EngineRunTrap
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.SinkReaderHeld
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.EngineReleaseFiles
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.NetworkFilePackets
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.SeedOutput
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.WriteOutput
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.ReplyOutputKept

namespace ProvableZdr.Gate.Proof.InvariantExtra
open Spec Spec.Gate LinuxUser Extra.EngineReplay

variable {h : List Edge} {s : KernelState} {w : Cursor} {d : Decision} {u : KernelState}
  {es : List Event}

/-- Extend the archived engine replay over one accepted edge from the source of history induction. -/
theorem replay_step (inv : Invariant installed h s w) (src : SourceFacts h s)
    (accepted : Engine.step P s d = .next u es) (edge : EdgeFactsBefore installed ⟨s,d,u,es⟩) :
    Extra.EngineReplay (h ++ [⟨s,d,u,es⟩]) u :=
  replayStepWiredSrc Premises.pid1HoldsSockets Premises.execPath Premises.seedReadFacts
    Premises.liveProcessor Premises.engineUserReady Premises.parentPendingCalls
    Premises.parentCloseSleepWait Premises.advanceParentEngineRun Premises.engineReplyPair
    Premises.exitGroupWalk Premises.exitStageUnpaid Premises.engineRunEnabled Premises.engineRunTrap
    Engine.prefixConfined Premises.sinkReaderHeld Premises.engineReleaseFiles
    Sub.ChildReadEnds.ForkSlot.pid1ChildWaits Premises.networkFilePackets Premises.seedOutput
    Premises.writeOutput Premises.replyOutputKept Premises.seedFiles
    Premises.replyFiles inv src accepted

end ProvableZdr.Gate.Proof.InvariantExtra
