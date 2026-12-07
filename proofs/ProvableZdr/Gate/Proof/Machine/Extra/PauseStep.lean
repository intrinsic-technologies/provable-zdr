import ProvableZdr.Gate.Proof.Machine.Extra.RunCopies
import ProvableZdr.Gate.Contracts.Launch.ForkPauseResume
import ProvableZdr.Gate.Contracts.Cleanup.TimerPacket
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs TwoProcessFrame LinuxUser.Syscalls SavedDebug

/-- A retry records the saved entry or its return, leaves peers in place,
and can update pipe data while retaining the live endpoints. -/
def RecordedRetry (k u : KernelData) (tid : Tid) (task : Task) (entry : SyscallEntry) : Prop :=
  ∃ (next : Task.Phase) (restart : Option Wait),
    (next = task.phase ∨ (∃ code, next = .interrupted entry code) ∨ ∃ v, next = .parked (entry.complete v)) ∧
    u.task? tid = some {task with phase := next, restartBlock := restart} ∧
    (∀ id, id ≠ tid → u.task? id = k.task? id) ∧
    u.current = k.current ∧ u.processes = k.processes ∧ u.openFiles = k.openFiles ∧ u.sockets = k.sockets ∧
    u.nextPidIdentity = k.nextPidIdentity ∧ u.spaces = k.spaces ∧ u.fileSystem = k.fileSystem ∧
    ∀ id, (k.pipe? id).isSome = true → (u.pipe? id).isSome = true

theorem recorded_retry_at {h s tid task entry wait d es k} (stop : KernelStop h s)
    (noStart : NoStarting s.external) (found : s.external.task? tid = some task) (phase : task.phase = .blocked entry wait)
    (frame : RecordedRetry s.external k tid task entry) {after : KernelState} (sameTasks : after.external.tasks = k.tasks) :
    let u := {s with external := k}
    KernelStop (h ++ [⟨s,d,after,es⟩]) u := by
  intro u
  obtain ⟨next,restart,recorded,here,other,current,processes,files,sockets,ident,spaces,disk,pipes⟩ := frame
  have group (id) : k.process? id = s.external.process? id := by simp only [KernelData.process?,processes]
  have init := Resources.initial stop noStart
  have usable : usableFiles k := by
    intro fd op atFile
    rw [files] at atFile
    have prev := stop.files fd op atFile
    cases tag : op.target <;> simp only [tag] at prev ⊢ <;> first
      | exact prev
      | exact pipes _ prev
      | simpa only [KernelData.socket?,sockets] using prev
  have rows : ∀ id t, k.task? id = some t → Row s.external id t := by
    intro id b row
    by_cases same : id = tid
    · subst id
      cases Option.some.inj (here.symm.trans row)
      by_cases samePhase : next = task.phase
      · subst next
        have old := init.rows _ _ found
        exact ⟨old.held,old.robust,old.store,old.start,old.blocked⟩
      have finished := recorded.resolve_left samePhase
      refine ⟨?_, (stop.exitWork _ _ found).1, ?_, ?_, ?_⟩
      · intro w held; rcases finished with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases held
      · intro w store; rcases finished with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases store
      · intro ctx a start; rcases finished with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases start
      · intro e w blocked; rcases finished with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases blocked
    · exact init.rows id b ((other id same).symm.trans row)
  have signals : ∀ id t p, k.task? id = some t → k.process? t.process = some p →
      ∀ signal : Signal.Info, signal ∈ t.pendingSignals ∨ signal ∈ p.sharedPending → Signal.defaultAction signal.number ≠ .stop := by
    intro id b p row proc signal queued
    by_cases same : id = tid
    · subst id
      cases Option.some.inj (here.symm.trans row)
      exact stop.signals _ _ _ found ((group _).symm.trans proc) signal queued
    · exact stop.signals _ _ _ ((other id same).symm.trans row) ((group _).symm.trans proc) signal queued
  apply stop_of_resource_rows stop files sockets ident usable rows signals (fun id => by
    change (k.space? id).bind (·.executable) = _; simp only [KernelData.space?,spaces])
  · apply debug_of_saved
    · intro id b row
      by_cases same : id = tid
      · subst id
        cases Option.some.inj (here.symm.trans row)
        have clear := saved_of_stop stop _ _ found
        rw [phase] at clear
        rcases recorded with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
        · exact saved_of_stop stop tid task found
        all_goals exact clear
      · exact saved_of_stop stop _ _ ((other id same).symm.trans row)
    · intro id b row user selected
      by_cases same : id = tid
      · subst id
        cases Option.some.inj (here.symm.trans row)
        rcases recorded with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
        · change task.phase = .user at user; rw [phase] at user; contradiction
        all_goals cases user
      · exact stop.liveDebug (current.symm.trans selected) ((other id same).symm.trans row) user
  · intro id b e row saved
    have previous : ∃ old, s.external.task? id = some old ∧ entryOf old.phase = some e := by
      by_cases same : id = tid
      · subst id
        cases Option.some.inj (here.symm.trans row)
        rcases recorded with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
        · exact ⟨task,found,saved⟩
        · exact ⟨task,found,by rw [phase]; exact saved⟩
        · cases saved
      · exact ⟨b,(other id same).symm.trans row,saved⟩
    obtain ⟨old,oldAt,oldEntry⟩ := previous
    exact issued_next (stop.issue _ _ _ oldAt oldEntry) _ ⟨_,oldAt,oldEntry⟩
      ⟨b,by simpa only [KernelData.task?,sameTasks] using row,saved⟩
  · intro id old new e w _ _ _ _ space _ _ args
    apply waitArgs_of_space (s := s) (u := u) _ disk args
    change k.space? new.space = s.external.space? old.space
    simp only [KernelData.space?,spaces,space]

theorem recorded_retry {h s tid task entry wait d es k} (stop : KernelStop h s)
    (noStart : NoStarting s.external) (found : s.external.task? tid = some task) (phase : task.phase = .blocked entry wait)
    (frame : RecordedRetry s.external k tid task entry) :
    let u := {s with external := k}
    KernelStop (h ++ [⟨s,d,u,es⟩]) u :=
  recorded_retry_at stop noStart found phase frame rfl


/-- Recording a reblock, signal interruption or return only updates the saved
phase and the clock. The selected CPU, live files and queued signals survive. -/
theorem recorded_step {h s tid task entry wait d es} (stop : KernelStop h s)
    (noStart : NoStarting s.external) (found : s.external.task? tid = some task) (phase : task.phase = .blocked entry wait)
    (time : TimeState) (next : Task.Phase)
    (recorded : next = task.phase ∨ next = .interrupted entry .ERESTARTNOHAND ∨
      ∃ value, next = .parked (entry.complete value)) :
    let observed := {sleepCaller s.external tid task entry with time}
    let u := {s with external := {observed.setTask tid {task with phase := next} with current := s.external.current}}
    KernelStop (h ++ [⟨s,d,u,es⟩]) u := by
  let t := {task with phase := next}
  let observed := {sleepCaller s.external tid task entry with time}
  let u := {s with external := {observed.setTask tid t with current := s.external.current}}
  have here : u.external.task? tid = some t := by
    change (KernelData.setTask _ tid t).task? tid = _
    simp [task?_setTask]
  have other (id) (ne : id ≠ tid) : u.external.task? id = s.external.task? id := by
    change (KernelData.setTask _ tid t).task? id = _
    rw [task?_setTask,ite_eq_right ne.symm]
    change (KernelData.setTask _ tid _).task? id = _
    rw [task?_setTask,ite_eq_right ne.symm]
    rfl
  apply recorded_retry stop noStart found phase
  exact ⟨next,task.restartBlock,recorded.imp_right (fun p => p.imp (fun eq => ⟨_,eq⟩) (fun h => h)),here,other,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ h => h⟩

/-- An accepted pause retry must have observed a deliverable signal. It only
moves its owner to the interrupted phase and retains the issuing context. -/
theorem pause_step {h s u tid task entry answers es} (stop : KernelStop h s) (mi : MachineInv s)
    (noStart : NoStarting s.external) (found : s.external.task? tid = some task)
    (blocked : task.phase = .blocked entry .pause) (accepted : Engine.step P s (.resume tid answers) = .next u es) :
    KernelStop (h ++ [⟨s,.resume tid answers,u,es⟩]) u := by
  obtain ⟨_,facts⟩ := mi.procs
  have off := Procs.blocked_off_current facts.tasks found blocked
  obtain ⟨result,raw,rfl⟩ := Resume.resume_cases accepted
  cases signal : task.signalPending with
  | true =>
    have ran := pause_resume_signalled answers (Engine.cpuInfo P) found blocked off signal mi.pid1.noKvm
    simp only [Syscalls.run,runOutcome,StateT.run_map,ran] at raw
    dsimp only [bind,Except.bind,Functor.map,Except.map] at raw
    cases answers <;> cases raw
    exact recorded_step stop noStart found blocked s.external.time _ (.inr (.inl rfl))
  | false =>
    let ctx : Context := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩
    let body := withDriverReleaseOnCompletion tid (resumeStep tid)
    have refused : body.run {ctx with failedGrowths := some []} = .error (.input .invalid) := by
      simp [ctx,body,withDriverReleaseOnCompletion,resumeStep,waitOperations,found,blocked,off,signal,
        bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
        throw,throwThe,MonadExceptOf.throw,StateT.lift]
    have failed := VM.growingStacks_run_error body ctx _ refused (by intro _ _ _ _ eq; cases eq)
    change Syscalls.run _ _ (growingStacks body) _ = _ at raw
    simp only [Syscalls.run,runOutcome,StateT.run_map] at raw
    unfold ctx at failed
    rw [failed] at raw
    cases raw

/-- PID 1's accepted sleep supplies the exact two-word clock sample. Its
saved return context is clear and the other tasks keep their protected waits. -/
theorem sleep_step {h s u task entry timer answers es} (stop : KernelStop h s) (mi : MachineInv s)
    (noStart : NoStarting s.external) (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.sleep timer)) (accepted : Engine.step P s (.resume pid1 answers) = .next u es) :
    KernelStop (h ++ [⟨s,.resume pid1 answers,u,es⟩]) u := by
  obtain ⟨_,facts⟩ := mi.procs
  have off := Procs.blocked_off_current facts.tasks found blocked
  obtain ⟨sec,ns,time,rfl,fits,observed,due⟩ := Cleanup.pid1_sleep_resume_packet mi.pid1.noKvm
    found blocked off (mi.pid1.pid1Quiet.not_pending found) accepted
  obtain ⟨rfl,rfl⟩ := sleep_resume_frame found blocked off fits observed due mi.pid1.noKvm accepted
  exact recorded_step stop noStart found blocked time _ (.inr (.inr ⟨0,rfl⟩))

/-- The accepted retry frame identifies the one source wait. Pause and
PID-1 clock expiry preserve all eight fields by their exact task updates. -/
theorem resume_of_waits {h s u tid answers es} (stop : KernelStop h s) (mi : MachineInv s)
    (noStart : NoStarting s.external) (step : Engine.step P s (.resume tid answers) = .next u es)
    (rest : ∀ task entry wait, s.external.task? tid = some task → task.phase = .blocked entry wait →
      wait ≠ .pause → (∀ timer, tid = pid1 → wait ≠ .sleep timer) →
      KernelStop (h ++ [⟨s,.resume tid answers,u,es⟩]) u) :
    KernelStop (h ++ [⟨s,.resume tid answers,u,es⟩]) u := by
  obtain ⟨_,_,task,entry,wait,_,_,found,blocked,_⟩ := (KernelFrame.resume mi step).trace
  by_cases paused : wait = .pause
  · subst wait; exact pause_step stop mi noStart found blocked step
  by_cases timer : ∃ timer, tid = pid1 ∧ wait = .sleep timer
  · obtain ⟨timer,rfl,rfl⟩ := timer
    exact sleep_step stop mi noStart found blocked step
  · exact rest task entry wait found blocked paused (fun clock parent eq => timer ⟨clock,parent,eq⟩)

end ProvableZdr.Gate.Proof.Extra.KernelStop
