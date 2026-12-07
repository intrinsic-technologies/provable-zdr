import ProvableZdr.Gate.Proof.Sub.ChildSetup.ParentReplyContext
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ParentReplyWait
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ParentResumeStep
import ProvableZdr.Gate.Proof.Sub.ChildSetup.PeerChannels
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentHandlers

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra ChildTrack ChildExecPath SealSite.ChildGate

/-- A non-fork parent syscall can leave the child's private code or reporter
registers only as they stood at entry. Its remaining obligation concerns the
handler's edits to the child's independently held table, cwd and pipe slots. -/
theorem child_parent_reply_of_channels {h s w u a es r} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (engine : ¬ ∃ tid, tid ≠ pid1 ∧ RecordedPhase h s tid .engine)
    (exiting : ¬ ∃ tid t work, tid ≠ pid1 ∧ s.external.task? tid = some t ∧ t.phase = .exiting work)
    (call : KernelData.PendingSyscall s.external pid1) (pending : s.external.pendingSyscall? pid1 = some call)
    (ordinary : Engine.syscallNumber call.entry.context ≠ 57)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) a (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) (step : Engine.step P s (.reply a) = .next u es)
    (channels : ∀ tid after, tid ≠ pid1 → outstandingChild h = some tid → r.kernel.task? tid = some after →
      ∃ before, s.external.task? tid = some before ∧ PeerChannels s.external r.kernel before after) :
    ChildTrack rules (h ++ [⟨s,.reply a,u,es⟩]) u := by
  apply extend (e := ⟨s,.reply a,u,es⟩) src.extra.childTrack step
    (headerNoChild_step_of_run inv src.machine src.prefixMachine src.extra.transfers src.extra.childTrack.1
      (fun _ impossible => nomatch impossible) step)
  · intro _ _ _ _ seen
    obtain ⟨ref,hit,num,_⟩ := Contracts.Attempt.call_reply (e := ⟨s,.reply a,u,es⟩) rfl seen
    cases Option.some.inj (pending.symm.trans hit)
    exact (ordinary (BitVec.eq_of_toNat_eq num.symm)).elim
  intro tid pre f tail p ph cut birth live walk index _
  have other : tid ≠ pid1 := by
    rintro rfl
    exact (by decide : ¬ 1 < pid1.val) birth.2.1
  cases found : u.external.task? tid with
  | none => exact ⟨.retired,by cases ph <;> exact found,retired_of_absent found⟩
  | some task =>
    obtain ⟨prior,completion⟩ := parent_reply_context inv src other index call pending ran done_
    obtain ⟨mid,stored,post⟩ := completion.peer found
    obtain ⟨before,was,body⟩ := channels tid mid other index stored
    have rows := body.trans post
    have alive : ∀ work, before.phase ≠ .exiting work := fun _ eq => exiting ⟨_,_,_,other,was,eq⟩
    obtain ⟨q,saved⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildSetup.ScheduleStep
      ProvableZdr.Gate.Proof.Sub.ChildSetup.resume_live_task) inv src was alive
    have image : childExecutable s tid ≠ some 4 := fun exe =>
      engine ⟨tid,other,record_engine_of_resume inv src.machine src.extra.childTrack other exe saved⟩
    have inside : ¬ Outside s tid := by
      intro out
      rcases out _ was with exe | ⟨work,eq⟩
      · exact image exe
      · exact alive _ eq
    let memory := ParentFileMemory.complete src.machine call pending ran done_ (parent_handler_memory inv src index call ran)
    have transport (arm : (∃ j, ph = .setup j) ∨ (∃ j, ph = .reporter j))
        (bytes : ∀ a, taskByte u tid a = taskByte s tid a) : Holds rules tid p ph u := by
      apply holds_parent walk.last arm (fun _ => blockedAt_parent_reply inv src.machine other call pending step
        (walk.last.1.2 image) (rows.descriptor was found _)) prior bytes
      exact fun _ => rows.setup was found
    cases ph with
    | setup j =>
      have frame := (SetupFrame.along_of_exec inv src other forkSpill forkEngine
        ExecIsolation.CompleteNoGrowthProof.execNoGrowth outsideKept cut birth live walk).resolve_left inside
      exact ⟨.setup j,.inl rfl,transport (.inl ⟨j,rfl⟩) (memory.task_read src.machine.peerPages.2 other
        frame.path.storage.memory frame.path.storage.regions frame.path.storage.isolated found)⟩
    | reporter j =>
      have state := (reporterState_of_walk inv src other cut birth live walk).resolve_left inside
      exact ⟨.reporter j,rfl,transport (.inr ⟨j,rfl⟩) (memory.task_read src.machine.peerPages.2 other
        state.2.1.1.memory state.1.regions state.1.mapped found)⟩
    | engine => exact (engine ⟨tid,other,pre,f,tail,p,cut,birth,live,walk⟩).elim
    | retired => exact (nomatch walk.last.2.symm.trans was)
    | engineExit | reporterExit | killed | loaderDeath => exact (nomatch walk.last.2.symm.trans saved)

end ProvableZdr.Gate.Proof.Sub.ChildSetup
