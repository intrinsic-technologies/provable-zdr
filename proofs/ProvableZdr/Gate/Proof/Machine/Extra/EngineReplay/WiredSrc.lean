import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SrcPremises
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitRows
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SeedRead
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.NetworkFiles
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentWait
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillGroup
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ScheduleWired
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitingSinkProof
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.PrepFork
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.RunEvent
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitReply
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ExecLiveAssembly
import ProvableZdr.Gate.Proof.Sub.GenModel.TrapContext
import ProvableZdr.Gate.Proof.Sub.GenModel.SoloCore
import ProvableZdr.Gate.Proof.Sub.KfFields.ChildQuietCarry
import ProvableZdr.Gate.Proof.Sub.KfFields.EngineRunCore
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkTurn
import ProvableZdr.Gate.Proof.Sub.GenModel.UserStep
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.RunCoreSource
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.Execve
import ProvableZdr.Gate.Proof.Sub.ChildExec.ReplyTaskFrame
import ProvableZdr.Gate.Proof.Sub.ChildExec.ExitFrame
import ProvableZdr.Gate.Proof.Sub.ChildFit.FitAt
import ProvableZdr.Gate.Proof.Sub.ChildFit.Exit
import ProvableZdr.Gate.Proof.Sub.ChildFit.Dispatch

/-! Replay of one accepted edge using only the source facts available in history induction. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate LinuxUser

theorem pid1BlockedNumber : Pid1BlockedNumber :=
  fun stop found phase => KernelStop.pid1_blocked_number stop found phase

theorem trapRetryCoreOf (context : Sub.GenModel.TrapContextReady) : TrapRetryCore :=
  Sub.GenModel.trapRetryCore context

theorem exitingSinkOf (keeps : ParentTurnKeepsSink) : ExitingSink :=
  fun inv src rec cur found phase step => exiting_sink keeps inv src rec cur found phase step

theorem sourceImageFrameOf (path : Src.ExecPathSrc) : SourceImageFrame := by
  intro h s w d u es tid inv src other step noFork
  apply Sub.ChildExec.ImageParts.imageStepFrameAt Sub.ChildExec.ReplyFrames.replyTaskFrame_closed
    Sub.ChildExec.ExitFrames.exitFrame inv src.machine other step noFork
  intro answers accepted hit task after
  exact .inl (Sub.ExecIsolation.exec_outside_core inv src.machine accepted hit
    (fun call pending number => path call inv src src.machine other pending number) task after)

theorem sourceExecQuietOf (held : Src.Pid1HoldsSocketsSrc) : SourceExecQuiet := by
  intro h s w inv src tid answers r call child _ current _ number ran
  exact Sub.ChildAssembly.execveQuietAt Sub.ChildFit.fatal_calm Sub.ChildFit.dispatch_calm
    call src.machine child (Sub.ChildFit.fitAtSockets (held inv src) src.machine child current) number ran

theorem engineReplyOutputOf (write : Src.WriteOutputSrc) (kept : Src.ReplyOutputKeptSrc) :
    EngineReplyOutput := by
  intro h j w answers finish events i q run joint b req weights loaded past s t saved next
    inv src rec cur launch pre source current found phase number alive step out
  by_cases one : (Engine.syscallNumber saved.context).toNat = Llama2c.SYS_write
  · exact write inv src rec cur launch pre source current found phase (.inl one) alive step out
  by_cases many : (Engine.syscallNumber saved.context).toNat = Llama2c.SYS_writev
  · exact write inv src rec cur launch pre source current found phase (.inr many) alive step out
  · exact kept inv src rec cur launch pre source current found phase one many number alive step out

theorem engineReplyFilesOf (files : Src.ReplyFilesSrc) : EngineReplyFiles := by
  intro h j w answers finish events i q run joint b req weights loaded past s t saved next
    inv src rec cur launch pre source current found phase number alive step out
  exact files inv src rec cur launch pre source current found phase number alive step out.solo

theorem replayStepWiredSrc (held : Src.Pid1HoldsSocketsSrc)
    (path : Src.ExecPathSrc) (seed : Src.SeedReadFactsSrc)
    (live : Src.LiveProcessorSrc) (ready : Src.EngineUserReadySrc)
    (sites : Src.ParentPendingCallsSrc)
    (parentReply : Src.ParentCloseSleepWaitSrc) (parentRun : Src.AdvanceParentEngineRunSrc)
    (pair : Src.EngineReplyPairSrc)
    (exitGroup : Src.ExitGroupWalkSrc) (exitUnpaid : Src.ExitStageUnpaidSrc)
    (enabled : Src.EngineRunEnabledSrc) (other : Src.EngineRunTrapSrc)
    (safe : Src.PrefixSafeSrc) (sink : Src.SinkReaderHeldSrc) (files : Src.EngineReleaseFilesSrc)
    (waits : Src.Pid1ChildWaitsSrc) (network : Src.NetworkFilePacketsSrc)
    (seedOutput : Src.SeedOutputSrc) (writeOutput : Src.WriteOutputSrc)
    (replyOutput : Src.ReplyOutputKeptSrc)
    (seedFiles : Src.SeedFilesSrc) (replyFiles : Src.ReplyFilesSrc)
    {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (accepted : Engine.step P s d = .next u es) : EngineReplay (h ++ [⟨s,d,u,es⟩]) u :=
  have exitKept : Sub.ChildExec.ImageParts.ExitFrame := Sub.ChildExec.ExitFrames.exitFrame
  have frame : SourceImageFrame := sourceImageFrameOf path
  have liveAt : ExecLive := KfSigkill.execLiveFromSource KfSigkill.pid1ResumeOthers frame KfSigkill.killFrame
    KfSigkill.execKeep KfSigkill.sigkillDfl_boot KfSigkill.sigkillDfl_step
  have retry : TrapRetryCore := trapRetryCoreOf Sub.GenModel.trapContextReady
  have core : RunCore := runCore
    (fun inv _ current ran => Sub.GenModel.runCorePid1 Sub.GenModel.runCorePid1Crypto inv current ran)
    (Sub.ChildAssembly.run_core_child_replayFromSource live)
    (fun inv src selected child image ran =>
      Sub.KfFields.EngineCore.of_solo (Sub.GenModel.soloUserCore_of ready) inv src selected child image ran)
  have keeps : ParentTurnKeepsSink := Sub.KfFields.SinkTurn.parentTurnKeepsSink sink
  replayStepOfSafeFromSource safe (sourceExecQuietOf held) frame liveAt (seedFactsOfReadFixed seed) seedOutput seedFiles retry core
    (advanceRunOfFromSource frame (advanceParentRunOfFromSource frame parentRun)
      (advanceEngineRunOfFromSource frame enabled (engineRunOtherOfTrapFromSource frame ready other)))
    (advanceReplyOfFromSource frame (advanceParentReplyOfFromSource frame (advanceParentPreparation sites)
      (advanceParentKillOfFromSource frame safe keeps (parentKillExitStatusOf (parentKillSourceStatusOf waits sites parentKillGroupAgrees)))
      (advanceParentEngineReplyOf sites parentReply))
      (advanceEngineReplyOfFromSource frame pair (engineReplyOutputOf writeOutput replyOutput) (engineReplyFilesOf replyFiles) (engineReplyExitOfFromSource frame exitKept exitGroupRows exitGroup (exitStageWalkOf files exitUnpaid))))
    (advanceScheduleWiredFromSource safe frame retry core (exitingSinkOf keeps) files Sub.KfFields.ChildQuiet.gateChildQuiet)
    (advanceResumeStopsFromSource frame waits pid1BlockedNumber)
    (advanceNetworkOfPacketsFromSource frame (networkPacketsOfQueries (networkOtherOfFiles network))) inv src accepted

end ProvableZdr.Gate.Proof.Extra.EngineReplay
