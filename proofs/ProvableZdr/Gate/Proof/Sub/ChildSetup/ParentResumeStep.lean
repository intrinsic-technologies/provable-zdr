import ProvableZdr.Gate.Proof.Sub.ChildSetup.ParentRows
import ProvableZdr.Gate.Proof.Sub.ChildSetup.RetryChannelFrame
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ScheduleStep
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkParentResume

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra ChildTrack ChildExecPath SealSite.ChildGate

/-- PID 1's retry preserves the live child's physical context, private bytes,
and all of its setup channels, including after a failed wait4 status copy. -/
theorem child_parent_resume {h s w u a es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (engine : ¬ ∃ tid, tid ≠ pid1 ∧ RecordedPhase h s tid .engine)
    (exiting : ¬ ∃ tid t work, tid ≠ pid1 ∧ s.external.task? tid = some t ∧ t.phase = .exiting work)
    (step : Engine.step P s (.resume pid1 a) = .next u es) : ChildTrack rules (h ++ [⟨s,.resume pid1 a,u,es⟩]) u := by
  apply extend (e := ⟨s,.resume pid1 a,u,es⟩) src.extra.childTrack step
    (headerNoChild_step_of_run inv src.machine src.prefixMachine src.extra.transfers src.extra.childTrack.1
      (fun _ impossible => nomatch impossible) step)
  · intro _ _ _ _ seen
    obtain ⟨_,t,e,w,found,ph,num,_⟩ := Contracts.Attempt.call_resume (e := ⟨s,.resume pid1 a,u,es⟩) rfl seen
    exact (src.machine.pid1Ctx.blocked_number found ph num.symm).elim
  intro tid pre f tail p ph cut birth live walk _ _
  have other : tid ≠ pid1 := by
    intro eq
    have bounds := birth.2.1
    rw [eq] at bounds
    exact (by decide : ¬ 1 < pid1.val) bounds
  cases found : u.external.task? tid with
  | none => exact ⟨.retired,by cases ph <;> exact found,retired_of_absent found⟩
  | some task =>
    obtain ⟨_,_,_,_,_,_,_,_,_,trace,_,_⟩ := (KernelFrame.resume src.machine step).trace
    obtain ⟨before,was,_⟩ := trace.others _ _ other found
    have alive : ∀ work, before.phase ≠ .exiting work := fun _ ph => exiting ⟨_,_,_,other,was,ph⟩
    obtain ⟨r,saved⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildSetup.ScheduleStep
      ProvableZdr.Gate.Proof.Sub.ChildSetup.resume_live_task) inv src was alive
    have inside : ¬ Outside s tid := by
      intro out
      rcases out _ was with exe | ⟨w,ph⟩
      · exact engine ⟨tid,other,record_engine_of_resume inv src.machine src.extra.childTrack other exe saved⟩
      · exact alive _ ph
    have transport (arm : (∃ j, ph = .setup j) ∨ (∃ j, ph = .reporter j))
        (bytes : ∀ a, taskByte u tid a = taskByte s tid a) : Holds rules tid p ph u := by
      apply holds_parent walk.last arm (blockedAt_parent_resume src.machine other walk.last.1.2 step)
        (fun _ shown => resume_parent_context src.machine other step shown) bytes
      intro j old channels
      exact ⟨setupTable_parent_resume src.machine other old found step,(retained_resume src.machine step).channels channels⟩
    let files : ParentFileMemory s.external u.external := .of_parent (parent_resume_memory src.machine (src.extra.prefixData src.machine) step)
    cases ph with
    | setup j =>
      have frame := (SetupFrame.along_of_exec inv src other forkSpill forkEngine
        ExecIsolation.CompleteNoGrowthProof.execNoGrowth outsideKept cut birth live walk).resolve_left inside
      exact ⟨.setup j,.inl rfl,transport (.inl ⟨j,rfl⟩)
        (files.task_read src.machine.peerPages.2 other frame.path.storage.memory frame.path.storage.regions frame.path.storage.isolated found)⟩
    | reporter j =>
      have state := (reporterState_of_walk inv src other cut birth live walk).resolve_left inside
      exact ⟨.reporter j,rfl,transport (.inr ⟨j,rfl⟩)
        (files.task_read src.machine.peerPages.2 other state.2.1.1.memory state.1.regions state.1.mapped found)⟩
    | engine => exact (engine ⟨tid,other,pre,f,tail,p,cut,birth,live,walk⟩).elim
    | retired => exact (nomatch walk.last.2.symm.trans was)
    | engineExit | reporterExit | killed | loaderDeath => exact (nomatch walk.last.2.symm.trans saved)

end ProvableZdr.Gate.Proof.Sub.ChildSetup
