import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.EngineRun
import ProvableZdr.Gate.Proof.Sub.KfFields.FileEndSource
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloAdmitted

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

/-- At the actual two stopped states, the kernel can look up both callers,
both dispositions are default, and the two routes deliver the same signal. -/
theorem engineTrapSites {h j w idx q run joint b req weights loaded past s i fault a u es}
    (inv : Invariant installed h j w) (src : SourceFacts h j)
    (record : Recorded h idx q run joint) (current : Current h idx q run.tid)
    (launch : runqLaunch gateElf b req weights run loaded)
    (safe : Llama2c.PrefixConfined engineElf) (pre : ProjectionPrefix run joint loaded run.steps past s)
    (source : NextSource run past j s) (owners : SoloOwners run.tid s.external)
    (actions : Files.defaultActions s.external)
    (jr : KernelData.UserExecution j.external run.tid) (ran : Attempt.run P j jr i = .trap fault a)
    (step : Engine.step P j (.run i) = .next u es) :
    ∃ (sr : KernelData.UserExecution s.external run.tid) (v : KernelState)
      (ja : TrapSite a run.tid) (sa : TrapSite v run.tid), ∃ sig rho jsp ssp,
      s.external.userExecution? run.tid = some sr ∧ Attempt.run P s sr i = .trap fault v ∧
      RunView run.tid run.sink soloPorts.sink a v ∧
      ja.caller.task.phase = .trapped fault ∧ sa.caller.task.phase = .trapped fault ∧
      ChildSpace rho jsp ssp a.external.backing v.external.backing ∧ MappedFileEnds jsp a.external v.external ∧
      a.external.space? ja.caller.task.space = some jsp ∧ v.external.space? sa.caller.task.space = some ssp ∧
      trapRoute a ja.caller.task fault = .ok sig ∧ trapRoute v sa.caller.task fault = .ok sig ∧
      Engine.forcedHandler ja.proc ja.caller.task sig = none ∧ Engine.forcedHandler sa.proc sa.caller.task sig = none := by
  have row := TaskAt.lookup jr.toTaskAt
  have user := Procs.user_of_isUser jr.user
  have live := source.live _ row (by simp [Task.exitWork,user])
  have psafe := safe _ _ _ _ _ _ _ _ launch.2.1
  have endAt := Sub.KfFields.file7_end_of_source inv src record current (Option.isSome_of_eq_some row) launch
  have standalone := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Stop
    ProvableZdr.Gate.Proof.Extra.EngineReplay.prefixCheckpoint) launch.2.1 psafe pre.history.admitted live
  have lengths := congrArg List.length launch.1
  have checkpoint : fileEndFacts j.external 7 = fileEndFacts s.external 7 :=
    endAt.trans (by rw [lengths]; exact standalone.symm)
  have entry := ChildMode.user_entry (source.context _ row (.inl user)) (by rw [row]; exact congrArg some user)
  have view : RunView run.tid run.sink soloPorts.sink j s :=
    ⟨congrArg (@Machine.ThreadContext.capture Unit) entry.view, entry.ext.sink,
      entry.ext.jointSelected.trans entry.ext.soloSelected.symm, entry.ext.phase, entry.ext.pages⟩
  obtain ⟨sr,lookup⟩ := view.caller jr
  have pair := profile_attempt jr sr entry (profileStepPair_of_hooks (liveOpen_hooks ..))
    (liveOpen_repairs ..) (Sub.GenModel.trapRetryUser run.tid i)
  rw [ran] at pair
  generalize soloRun : Attempt.run P s sr i = result at pair
  cases pair with
  | @trap _ _ v paired =>
    obtain ⟨t,jrow,jphase⟩ := Procs.attempt_trap_phase i jr ran
    obtain ⟨ref,jref,jtask⟩ := taskAt?_of_task? jrow
    obtain ⟨st,srow,sphase⟩ := Procs.attempt_trap_phase i sr soloRun
    obtain ⟨other,sref,stask⟩ := taskAt?_of_task? srow
    obtain ⟨_,groups,threads⟩ := Files.attempt_processes generatedPlatformFrame i jr (.inr (.inr ⟨_,ran⟩))
    have same := threads run.tid
    rw [row,jrow] at same
    have identity := Option.some.inj same
    obtain ⟨_,facts⟩ := src.machine.procs
    have leader := (congrArg Task.process jtask).trans (identity.trans (facts.leaders _ _ row))
    obtain ⟨proc,was⟩ := Procs.row_process facts.tasks row
    have present : a.external.process? ref.task.process = some proc := by
      simpa only [KernelData.process?,groups,jtask,identity] using was
    have own := owners.attempt sr (.inr (.inr ⟨_,soloRun⟩))
    have sleader := (own.owner _ _ (TaskAt.lookup other)).2
    obtain ⟨sp,pg,_⟩ := own.group _ (TaskAt.lookup other)
    have spg : v.external.process? other.task.process = some sp := sleader ▸ pg
    obtain ⟨x,y,rho,jsp,ssp,pages⟩ := paired.ext.pages
    have left : a.external.space? ref.task.space = some x := by
      simpa only [KernelData.currentSpace?,KernelData.currentTask?,paired.ext.jointSelected,
        Option.bind_some,TaskAt.lookup ref] using jsp
    have right : v.external.space? other.task.space = some y := by
      simpa only [KernelData.currentSpace?,KernelData.currentTask?,paired.ext.soloSelected,
        Option.bind_some,TaskAt.lookup other] using ssp
    have cut := (extend_solo_prefix pre.history.admitted live []).1
    simp only [List.append_nil,Ladder.trace] at cut
    have only : CheckpointRegions sr.space 7 := CheckpointRegions.ofPrefix psafe
      (ds := past.map Edge.decision) (t := sr.task) (cut ▸ TaskAt.lookup sr.toTaskAt)
      (cut ▸ (Option.some_get sr.spacePresent).symm)
    have jf := (Files.attempt_frame (Files.generatedStepFrame_of_platform generatedPlatformFrame) i jr (.inr (.inr ⟨_,ran⟩))).filesystem
    have sf := (Files.attempt_frame (Files.generatedStepFrame_of_platform generatedPlatformFrame) i sr (.inr (.inr ⟨_,soloRun⟩))).filesystem
    have «ends» := mappedEndsOfCheckpoint pages.regions (trapRegions sr soloRun only (TaskAt.lookup other) right)
      (show fileEndFacts a.external 7 = fileEndFacts v.external 7 from by simpa only [fileEndFacts,jf,sf] using checkpoint)
    have stopped := runView_of_generated paired
    obtain ⟨gap,sig,signal⟩ := Extra.ChildTrack.trap_signal_of_next jr ran ref step
    have route : trapRoute a ref.task fault = .ok sig := by
      cases eof : Signal.pastEndFault a.external ref.task fault <;> simp [eof] at signal <;> simp [trapRoute,gap,eof,signal]
    have sg := attemptProcesses sr (.inr (.inr ⟨_,soloRun⟩))
    exact ⟨sr,v,⟨ref,jref,proc,present,leader⟩,⟨other,sref,sp,spg,sleader⟩,sig,rho,x,y,
      lookup,soloRun,stopped,(congrArg Task.phase jtask).trans jphase,(congrArg Task.phase stask).trans sphase,
      pages,«ends»,left,right,route,(pages.trapRoute «ends» left right stopped.cpu fault).symm.trans route,
      forcedHandler_of_disposition (src.machine.defaultActions _ _ was sig),
      forcedHandler_of_disposition (actions _ _ (by simpa only [KernelData.process?,sg] using spg) sig)⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
