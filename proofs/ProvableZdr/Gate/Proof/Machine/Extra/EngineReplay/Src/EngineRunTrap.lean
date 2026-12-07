import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloGroupExit
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.TrapSites
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.TrapWalk
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.TrapInline
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.TrapCleanup
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.TrapJoint
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.Path
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.WiredSrc

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.EngineProjection

/-- A joint engine trap extends the current record, whether the standalone kernel
stages cleanup or publishes its exit during the instruction. -/
theorem engineRunTrapSrc (safe : Llama2c.PrefixConfined engineElf) :
    EngineRunTrapSrc := by
  intro h j w i u es tid jr inv src current child engine registered trapped step
  obtain ⟨fault,a,ran⟩ := trapped
  have row := TaskAt.lookup jr.toTaskAt
  have user : jr.task.phase = .user := Procs.user_of_isUser jr.user
  have jrLive : jr.task.exitWork = none := by rw [Task.exitWork,user]
  obtain ⟨rfl,gone,noDelivery⟩ := jointTrapResult src jr registered child engine ran step
  apply trapRowsStep (sourceImageFrameOf execPathSrc) inv src current child row step gone noDelivery
  intro idx q run joint b req weights loaded past s rec cur launch who pre source
  subst tid
  have live := source.live _ row jrLive
  obtain ⟨owners,_,actions⟩ := soloFactsAtPrefix launch safe pre.history.admitted live
  obtain ⟨sr,v,ja,sa,sig,rho,jsp,ssp,soloRegistered,soloRun,stopped,jphase,sphase,pages,files,jl,sl,
    route,soloRoute,jdefault,sdefault⟩ := engineTrapSites inv src rec cur launch safe pre source owners actions jr ran step
  have srow := TaskAt.lookup sr.toTaskAt
  have groups := (Files.attempt_processes generatedPlatformFrame i sr (.inr (.inr ⟨_,soloRun⟩))).2.1
  have pg : s.external.process? run.tid.toProcessId = some sa.proc := by
    simpa only [KernelData.process?,groups,sa.leader] using sa.group
  have soloGroup := soloGroupExitNone_atPrefix launch safe pre.history.admitted live srow
    (Procs.user_of_isUser sr.user) sa.proc pg
  obtain ⟨jgroup,defer,t,atEnd,phase,committed,ready⟩ := jointTrapCleanup (sig := sig) inv src rec cur child engine jr ran ja jphase
  obtain ⟨retired,sk,soloOutcome,spipes,soloWork⟩ := soloTrapOutcome (safe _ _ _ _ _ _ _ _ launch.2.1)
    pre.history.admitted live sr soloRegistered soloRun sa sphase owners defer.ordinary soloGroup soloRoute sdefault
  obtain ⟨jointOutcome,jpipes⟩ := defer.outcome sig
  have entry := ChildMode.user_entry (source.context _ row (.inl user)) (by rw [row]; exact congrArg some user)
  have sinks : Llama2c.pipeBytes {a with external := ja.queued sig} run.sink =
      Llama2c.pipeBytes {v with external := sk} soloPorts.sink := by
    simpa only [Llama2c.pipeBytes,KernelData.pipe?,jpipes,spipes] using stopped.sink
  obtain ⟨js,ss,same⟩ := paired_fatal_dispatch registered soloRegistered
    (congrArg (@Machine.ThreadContext.capture Unit) entry.view) entry.ext.sink ran soloRun ja sa pages files jl sl
    stopped.cpu route jdefault sdefault jointOutcome soloOutcome sinks
  have after := (Step.Result.next.inj (step.symm.trans js)).1
  subst u
  obtain ⟨_,facts⟩ := src.machine.procs
  have clear : NoChildNotification ⟨j,.run i,_,[.trap run.tid fault]⟩ :=
    ⟨facts.noNotification,(runEdits_notify (KernelFrame.run_edits src.machine step)).trans facts.noNotification⟩
  refine ⟨_,_,engineTrapWalk pre live current engine clear step ss same atEnd phase ?_⟩
  cases ret : retired with
  | false =>
    refine .inl ⟨rfl,?_⟩
    simpa only [stagedWork,soloGroup,jgroup] using soloWork ret
  | true =>
    refine .inr ⟨?_,committed,ready⟩
    simp [fatalExitEvents,stagedWork,jgroup]

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
