import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.EngineRun
import ProvableZdr.Gate.Proof.Sub.GenModel.SoloCore

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

/-- A completed joint engine instruction has the same event latch as the completed solo
instruction. Readiness at the end of this extended prefix clears the latch, including when
the instruction needed a page repair or stack growth before completing. -/
theorem completedEngineEvent (ready : Sub.GenModel.EngineUserReady) {h j i tid after}
    (held : EngineReplay h j) (child : tid ≠ pid1) (engine : childExecutable j tid = some 4)
    {jr : KernelData.UserExecution j.external tid} (found : j.external.userExecution? tid = some jr)
    (ran : Attempt.run P j jr i = .completed after) : after.Current_Event = .No_Event := by
  have row := TaskAt.lookup jr.toTaskAt
  have user : jr.task.phase = .user := by
    have active := jr.user
    change jr.task.phase.isUser = true at active
    cases ph : jr.task.phase <;> simp_all [Task.Phase.isUser]
  have alive : jr.task.exitWork = none := by rw [Task.exitWork,user]
  obtain ⟨idx,q,run,joint,b,req,weights,loaded,rfl,rec,cur,origin,launch⟩ :=
    held.locateAwake (t := jr.task) child row alive engine (by intro ctx parked; cases user.symm.trans parked)
  obtain ⟨past,solo,pre,here⟩ := held.walk rec origin launch
  have source := here cur
  have live := source.live _ row alive
  have cpu := ChildMode.user_entry (source.context _ row (.inl user)) (by rw [row]; exact congrArg some user)
  have view : RunView run.tid run.sink soloPorts.sink j solo :=
    ⟨congrArg (@Machine.ThreadContext.capture Unit) cpu.view,cpu.ext.sink,
      cpu.ext.jointSelected.trans cpu.ext.soloSelected.symm,cpu.ext.phase,cpu.ext.pages⟩
  obtain ⟨sr,lookup⟩ := view.caller jr
  have pair := profile_attempt jr sr cpu (profileStepPair_of_hooks (liveOpen_hooks ..))
    (liveOpen_repairs ..) (Sub.GenModel.trapRetryUser run.tid i)
  rw [ran] at pair
  generalize soloRun : Attempt.run P solo sr i = result at pair
  cases pair with
  | @completed _ next rel =>
    have accepted : Engine.step P solo (.run i) = .next next [] := by simp [Engine.step,sr.selected,lookup,soloRun]
    let ds := past.map Edge.decision ++ [.run i]
    have state : (Ladder.trace P loaded ds).state = next := by
      simpa [ds,Ladder.trace,Ladder.exitStatus?,accepted] using (extend_solo_prefix pre.history.admitted live [.run i]).1
    have ending : (Ladder.trace P loaded ds).ending = .exhausted := by
      simpa [ds,Ladder.trace,Ladder.exitStatus?,accepted] using live_prefix_ending pre.history.admitted live [.run i]
    have phase := (run_completed_user soloRun).1
    have core := ready launch.2.1 ds ending (state ▸ rel.ext.soloSelected) (state ▸ phase)
    rw [state] at core
    exact (congrArg (fun cpu : X86.State Unit => cpu.Current_Event) rel.view).trans core.event

/-- The remaining exceptional run starts an unrepaired trap in the engine itself. -/
def EngineRunTrap : Prop :=
  ∀ {h s w i u es tid} {jr : KernelData.UserExecution s.external tid},
    Invariant installed h s w → SourceFacts h s → s.external.current = some tid → tid ≠ pid1 →
    childExecutable s tid = some 4 → s.external.userExecution? tid = some jr →
    (∃ trap after, Attempt.run P s jr i = .trap trap after) →
    Engine.step P s (.run i) = .next u es → EngineReplay (h ++ [⟨s,.run i,u,es⟩]) u

theorem engineRunOtherOfTrapFromSource (frame : SourceImageFrame) (ready : Sub.GenModel.EngineUserReady)
    (trap : EngineRunTrap) : EngineRunOther := by
  intro h s w i u es tid jr inv src current child found kind step
  by_cases engine : childExecutable s tid = some 4
  · rcases kind with trapped | ⟨after,ran,event⟩
    · exact trap inv src current child engine found trapped step
    · exact (event (completedEngineEvent ready src.extra.replay child engine found ran)).elim
  · have user := jr.user
    change jr.task.phase.isUser = true at user
    apply preExecChildRunFromSource (t := jr.task) frame inv src current child (TaskAt.lookup jr.toTaskAt) _ engine step
    have phase : jr.task.phase = .user := by
      cases ph : jr.task.phase <;> simp_all [Task.Phase.isUser]
    rw [Task.exitWork,phase]

end ProvableZdr.Gate.Proof.Extra.EngineReplay
