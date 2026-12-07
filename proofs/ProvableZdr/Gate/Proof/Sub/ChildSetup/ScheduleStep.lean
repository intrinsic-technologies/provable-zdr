import ProvableZdr.Gate.Proof.Sub.ChildSetup.ScheduledReporter
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReporterWriteSource
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ExitStep
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra ChildTrack Sub.ChildExecPath SealSite.ChildGate

/-- Before the reporter, the child cannot be waiting for a retry. An issued
setup call holds the CPU, so a switch to a different task has no pending
setup return to complete. -/
private theorem setup_schedule {h s w u tid p j pick es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (cpu : ChildProcessor s tid) (inside : ¬ Outside s tid)
    (plain : ∀ t e c, s.external.task? tid = some t → t.phase ≠ .interrupted e c)
    (held : Holds rules tid p (.setup j) s) (different : s.external.current ≠ some pick)
    (step : Engine.step P s (.schedule pick) = .next u es) : Holds rules tid p (.setup j) u := by
  have phases := KfFields.TaskPhases.of_source inv src
  have kernel := KernelFrame.schedule src.machine step
  have absent (e : SyscallEntry) (saved : taskResume? s tid = some (entryView e)) : False := by
    obtain ⟨t,found⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildWalk
      ProvableZdr.Gate.Proof.Extra.ChildTrack.resume_found) saved
    cases ph : t.phase with
    | syscall entry =>
      have cur := phases.pending tid t entry found ph
      have ne : pick ≠ tid := fun eq => different (eq ▸ cur)
      rw [VM.engine_schedule_other_pending cur found ph ne] at step
      contradiction
    | blocked entry wait =>
      exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupWalkSource
        ProvableZdr.Gate.Proof.Sub.ChildExecPath.SetupFrame.no_wait) plain held inside found (.inl ⟨wait,ph⟩)
    | interrupted entry code => exact plain _ _ _ found ph
    | user =>
      simp only [taskResume?,found,Option.bind_eq_bind,Option.bind_some,ph] at saved
      split at saved <;> cases saved
    | _ => simp [taskResume?,entryView,found,ph] at saved
  have restore {r : Extra.Resume} (saved : taskResume? u tid = some r) :
      taskResume? s tid = some r ∧ ∀ a, taskByte u tid a = taskByte s tid a := by
    obtain ⟨t,found⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildWalk
      ProvableZdr.Gate.Proof.Extra.ChildTrack.resume_found) saved
    obtain ⟨_,was,space,_⟩ := kernel.tasks.tasks tid t found
    refine ⟨?_,fun _ => ?_⟩
    · cases (SwitchContext.schedule cpu src.machine step was).context saved with
      | saved same => exact same
      | completed _ _ source => exact (absent _ source).elim
      | restarted _ _ _ hit ph => exact (plain _ _ _ hit ph).elim
    · simp only [taskByte,found,was,Option.bind_eq_bind,Option.bind_some,space,
        KernelData.space?,kernel.stored.spaces,kernel.stored.backing]
  refine ⟨⟨?_,blockedAt_schedule src.machine held.1.2 step⟩,?_⟩
  · intro r hit
    obtain ⟨saved,read⟩ := restore hit
    simpa only [ArmRegs.holds,InRegion,taskBytes,read] using held.1.1 _ saved
  · intro r hit
    obtain ⟨saved,read⟩ := restore hit
    obtain ⟨table,arm,_⟩ := held.2 _ saved
    obtain ⟨_,tab,channels⟩ := (MarkerResources.schedule src.machine step).setup table (SetupChannels.of_row held.2 saved)
    exact ⟨tab,by simpa only [ArmPosition,ArmRegs.holds,InRegion,taskBytes,read] using arm,
      channels.cwd,channels.input,channels.output,channels.status,channels.flag⟩

private theorem resume_live_task {h s w tid t} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (found : s.external.task? tid = some t) (live : ∀ work, t.phase ≠ .exiting work) :
    ∃ r, taskResume? s tid = some r := by
  have rows := KfFields.TaskPhases.of_source inv src
  cases ph : t.phase with
  | user => simp [taskResume?,found,ph,rows.user _ _ found ph]
  | trapped trap => exact (rows.untrapped _ _ found _ ph).elim
  | exec => exact (KernelFrame.noExecPhase src.machine found ph).elim
  | exiting work => exact (live _ ph).elim
  | _ => simp [taskResume?,found,ph]

/-- Extend the archived incarnation across a switch, including a fatal signal
and a restart of an interrupted reporter. -/
theorem child_schedule {h s w u pick es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (engine : ¬ ∃ tid, tid ≠ pid1 ∧ RecordedPhase h s tid .engine)
    (exiting : ¬ ∃ tid t work, tid ≠ pid1 ∧ s.external.task? tid = some t ∧ t.phase = .exiting work)
    (different : s.external.current ≠ some pick) (step : Engine.step P s (.schedule pick) = .next u es) :
    ChildTrack rules (h ++ [⟨s,.schedule pick,u,es⟩]) u := by
  apply extend (e := ⟨s,.schedule pick,u,es⟩) src.extra.childTrack step
  · exact headerNoChild_step_of_run inv src.machine src.prefixMachine src.extra.transfers src.extra.childTrack.1
      (fun _ impossible => nomatch impossible) step
  · intro _ _ _ _ seen
    change none = some _ at seen
    cases seen
  intro tid pre f tail p ph cut birth history walk _ _
  have other : tid ≠ pid1 := by
    intro eq
    have bound := birth.2.1
    rw [eq] at bound
    exact (by decide : ¬ 1 < pid1.val) bound
  cases hit : u.external.task? tid with
  | none => exact ⟨.retired,by cases ph <;> exact hit,retired_of_absent hit⟩
  | some t =>
    obtain ⟨before,was,_⟩ := (KernelFrame.schedule src.machine step).tasks.tasks tid t hit
    have alive : ∀ work, before.phase ≠ .exiting work := fun _ ph => exiting ⟨_,_,_,other,was,ph⟩
    obtain ⟨r,saved⟩ := resume_live_task inv src was alive
    have inside : ¬ Outside s tid := by
      intro out
      rcases out _ was with exe | ⟨w,ph⟩
      · exact engine ⟨tid,other,record_engine_of_resume inv src.machine src.extra.childTrack other exe saved⟩
      · exact alive _ ph
    have died {work} (phase : t.phase = .exiting work) : Holds rules tid p .killed u := by
      refine ⟨⟨⟨t,work,hit,phase⟩,?_⟩,by simp [taskResume?,hit,phase]⟩
      intro _ a e wait found blocked
      cases Option.some.inj (hit.symm.trans found)
      cases phase.symm.trans blocked
    cases ph with
    | setup j =>
      by_cases dead : ∃ work, t.phase = .exiting work
      · obtain ⟨_,ph⟩ := dead
        exact ⟨.killed,trivial,died ph⟩
      obtain ⟨frame,plain⟩ := (SetupFrame.along_uninterrupted_of_exec inv src other forkSpill forkEngine
        ExecIsolation.CompleteNoGrowthProof.execNoGrowth outsideKept cut birth history walk).resolve_left inside
      exact ⟨.setup j,.inl rfl,setup_schedule inv src frame.path.cpu inside plain walk.last different step⟩
    | reporter j =>
      by_cases dead : ∃ work, t.phase = .exiting work
      · obtain ⟨_,ph⟩ := dead
        exact ⟨.killed,trivial,died ph⟩
      have physical := (reporterState_of_walk inv src other cut birth history walk).resolve_left inside
      exact ⟨.reporter j,rfl,reporter_schedule src.machine physical.2.1.1.cpu walk.last step⟩
    | engine => exact (engine ⟨tid,other,pre,f,tail,p,cut,birth,history,walk⟩).elim
    | retired => exact (nomatch walk.last.2.symm.trans was)
    | engineExit | loaderDeath | killed | reporterExit => exact (nomatch walk.last.2.symm.trans saved)

end ProvableZdr.Gate.Proof.Sub.ChildSetup
