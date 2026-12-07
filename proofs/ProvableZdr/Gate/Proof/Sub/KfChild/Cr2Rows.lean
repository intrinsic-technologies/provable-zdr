import ProvableZdr.Gate.Proof.Machine.ScheduleRows

/-! # Saved fault records through signal delivery, syscall completion and a switch

`ScheduleRows.Kept` keeps each task's process, filters and mask (`ScheduleRows.taskRow`), but not
its saved fault record. `FaultRows.Same` is that missing row: each table key keeps its tasks'
`signalFault`. Its proofs follow `ScheduleRows` step for step, using the private `ScheduleRows`
frames where a step needs `Files.DeliveryReady` at an intermediate kernel. -/

namespace ProvableZdr.Gate.Proof.Sub.KfChild
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Every task's saved fault address is 0. -/
def Clear (k : KernelData) : Prop :=
  ∀ tid task, k.task? tid = some task → task.signalFault.cr2 = 0

namespace FaultRows

/-- Each table key keeps its tasks' saved fault records. -/
def Same (k u : KernelData) : Prop :=
  ∀ id, (u.task? id).map Task.signalFault = (k.task? id).map Task.signalFault

theorem Same.refl (k : KernelData) : Same k k := fun _ => rfl

theorem Same.trans {a b c : KernelData} (ab : Same a b) (bc : Same b c) : Same a c :=
  fun id => (bc id).trans (ab id)

theorem Same.of_tasks {k u : KernelData} (tasks : u.tasks = k.tasks) : Same k u :=
  fun id => by simp only [KernelData.task?, tasks]

theorem Same.clear {k u : KernelData} (h : Same k u) (old : Clear k) : Clear u := by
  intro id t got
  have row := h id
  rw [got, Option.map_some] at row
  obtain ⟨prior, found, same⟩ := Option.map_eq_some_iff.mp row.symm
  rw [← same]
  exact old id prior found

theorem modify_task (k : KernelData) (id : Tid) (f : Task → Task)
    (eq : ∀ t, (f t).signalFault = t.signalFault) : Same k (k.modifyTask id f) := by
  intro q
  rw [task?_modifyTask]
  split
  · subst q
    simp only [Option.map_map, Function.comp_def, eq]
  · rfl

theorem set_task (k : KernelData) (id : Tid) (t : Task) {b : Task} (found : k.task? id = some b)
    (eq : t.signalFault = b.signalFault) : Same k (k.setTask id t) := by
  intro q
  rw [task?_setTask]
  split
  · subst q
    simp only [found, Option.map_some, eq]
  · rfl

set_option maxHeartbeats 1800000 in
/-- A staged group exit changes pending signals and task phases only. -/
theorem group_exit (k : KernelData) (pid proc status members) :
    Same k (VM.startGroupExitMembers k pid proc status members) := by
  unfold VM.startGroupExitMembers
  apply Same.trans _ (Same.of_tasks rfl)
  apply List.foldlRecOn (motive := Same k)
  · exact Same.of_tasks rfl
  · rintro v prior ⟨tid, task⟩ _
    have retarget := Procs.retarget_invariant (Same k)
      (fun v id h => h.trans (modify_task v id _ (fun _ => rfl))) v tid task (~~~task.blockedSignals) prior
    unfold Syscalls.Exit.beginThread
    simp only [Id.run]
    split
    · exact prior
    · repeat' first
        | exact retarget.trans (modify_task _ _ _ (fun _ => rfl))
        | exact (retarget.trans (modify_task _ _ _ (fun _ => rfl))).trans (Same.of_tasks rfl)
        | split

theorem fatal {s u : KernelState} {pid status es out}
    (ready : Files.DeliveryReady s.external)
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es false = .next u out) :
    Same s.external u.external := by
  by_cases init : pid = .namespaceInit
  · subst pid
    exact ((privconst% ProvableZdr.Gate.Proof.Files.CreateRun ProvableZdr.Gate.Proof.Files.fatal_init) ready.root ran).elim
  obtain ⟨task, found, identity⟩ := Option.map_eq_some_iff.mp ready.init
  have permitted : pid.requireNotGlobalInit s.external.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit, init]
  rw [Files.fatal_delivery_eq] at ran
  change (match Syscalls.runOutcome s.external [] (Syscalls.Exit.fatal pid status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u out at ran
  cases group : s.external.process? pid with
  | some g =>
    rw [fatal_with_peer _ _ group (Procs.fatal_has_peer found identity init) permitted] at ran
    cases ran
    exact group_exit _ _ _ _ _
  | none =>
    have missing (c : Syscalls.Context) (same : c.kernel = s.external) :
        (Syscalls.Exit.fatal pid status).run c = .error (.invariant "an exiting thread group is missing") := by
      unfold Syscalls.Exit.fatal
      simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, same, permitted,
        Syscalls.liftRequire, StateT.run_pure, Files.commit_group_eq, group]
      rfl
    simp only [Syscalls.runOutcome, missing {kernel := s.external, answers := []} rfl] at ran
    contradiction

theorem dequeue {k : KernelData} {id t} (found : k.task? id = some t) (info : Signal.Info) :
    Same k (Files.dequeueSignal k id t info) := by
  unfold Files.dequeueSignal
  refine Same.trans ?_ (modify_task _ _ _ (fun _ => rfl))
  split
  · exact set_task _ _ _ found rfl
  · exact Same.of_tasks rfl

theorem finish_frame {s u : KernelState} {es out interrupted}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery) s es interrupted = .next u out) :
    Same s.external u.external := by
  rw [Files.finish_signal_eq] at ran
  cases interrupted with
  | none => cases ran; exact .refl _
  | some v => obtain ⟨_,_⟩ := v; cases ran; exact .refl _

theorem finish_wake {s u : KernelState} {t es out interrupted}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      {s with external := if (s.external.task? t).any (·.sharedSignalWake) then
        s.external.modifyTask t fun task => {task with sharedSignalWake := false} else s.external}
      es interrupted = .next u out) : Same s.external u.external := by
  split at ran
  · exact (modify_task _ t (fun task => {task with sharedSignalWake := false}) (fun _ => rfl)).trans
      (finish_frame ran)
  · exact finish_frame ran

theorem delivery_up_to_frame {p : Machine.Platform} (fuel : Nat) {s u : KernelState} {t es out intr growth}
    (ready : Files.DeliveryReady s.external)
    (ran : Engine.deliverSignalsUpTo p fuel s t es intr growth = .next u out) : Same s.external u.external := by
  induction fuel generalizing s with
  | zero =>
    rw [Engine.deliverSignalsUpTo] at ran
    exact finish_wake ran
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran <;> try exact finish_wake ran
    rename_i task isTask
    split at ran <;> try exact finish_wake ran
    rename_i info selected
    split at ran <;> try contradiction
    rename_i proc isProc
    let k := Files.dequeueSignal s.external t task info
    have prior := dequeue isTask info
    have kept := (privconst% ProvableZdr.Gate.Proof.Machine.ScheduleRows ProvableZdr.Gate.Proof.ScheduleRows.dequeue)
      isTask info
    have next : Files.DeliveryReady k :=
      (privconst% ProvableZdr.Gate.Proof.Machine.ScheduleRows ProvableZdr.Gate.Proof.ScheduleRows.Kept.ready) kept ready
    have retry (later : Engine.deliverSignalsUpTo p fuel {s with external := k} t es intr growth = .next u out) :=
      prior.trans (ih next later)
    split at ran
    · exact retry ran
    · rename_i notIgnored
      have isDefault : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases ready.actions _ _ isProc _ with default | ignored
        · exact default
        · simp [Signal.Action.ignores,ignored] at notIgnored
      simp only [isDefault,bne_self_eq_false,Bool.false_eq_true,ite_false] at ran
      change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) = Step.Result.next u out at ran
      by_cases protected_ : (k.unkillable task.process && !Signal.unblockable info.number) = true
      · rw [ite_eq_left protected_] at ran
        exact retry ran
      · rw [ite_eq_right protected_] at ran
        cases act : Signal.defaultAction info.number <;> rw [act] at ran <;> try contradiction
        exact prior.trans (fatal (s := {s with external := k}) next ran)

theorem refresh {s u : KernelState} {tid es out}
    (step : Rseq.onUserReturn tid (.next s es) = .next u out) : Same s.external u.external := by
  simp only [Rseq.onUserReturn] at step
  cases checked : Rseq.refreshIfNotified s.external tid with
  | error stop => rw [checked] at step; cases stop <;> contradiction
  | ok k =>
    rw [checked] at step
    cases step
    unfold Rseq.refreshIfNotified at checked
    split at checked
    · apply Files.refresh_relation Same Same.refl (fun a b => Same.trans a b) _ _ _ checked
      · intro k u addr bytes ok
        exact Same.of_tasks (Contracts.Attempt.copyToUser_frame ok).1.tasks
      · exact fun _ _ => modify_task _ _ _ (fun _ => rfl)
      · exact fun _ _ => modify_task _ _ _ (fun _ => rfl)
    · cases checked; exact .refl _

theorem with_refresh {s u : KernelState} {tid out} {result : Step.Result}
    (run : Rseq.onUserReturn tid result = .next u out)
    (preserve : ∀ {v es}, result = .next v es → Same s.external v.external) : Same s.external u.external := by
  cases result with
  | next v es => exact (preserve rfl).trans (refresh run)
  | _ => cases run

/-- Signal delivery with default dispositions keeps every saved fault record. -/
theorem delivery {p : Machine.Platform} {s u : KernelState} {t es out intr growth}
    (ready : Files.DeliveryReady s.external)
    (ran : Engine.deliverSignals p s t es intr growth = .next u out) : Same s.external u.external := by
  unfold Engine.deliverSignals at ran
  apply with_refresh ran
  intro v emitted dispatch
  split at dispatch
  · split at dispatch <;> first | exact delivery_up_to_frame _ ready dispatch | exact finish_frame dispatch
  · exact finish_frame dispatch

/-- Completing a call keeps every saved fault record, from the kernel the handler produced. -/
theorem complete {p s u t es} {r : Syscalls.Result} (ready : Files.DeliveryReady r.kernel)
    (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp)
    (step : Engine.completeSyscall p s t r = .next u es) : Same r.kernel u.external := by
  cases out : r.outcome with
  | returns value =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at step
    split at step <;> try contradiction
    split at step
    · exact absurd step ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
    cases caller : r.kernel.pendingSyscall? t with
    | none => simp [caller] at step
    | some c =>
      simp only [caller] at step
      obtain ⟨_, found, phase⟩ := pendingSyscall_lookup c
      have active := set_task r.kernel t {c.task with phase := .user} found rfl
      have kept := (privconst% ProvableZdr.Gate.Proof.Machine.ScheduleRows ProvableZdr.Gate.Proof.ScheduleRows.set_task)
        r.kernel t {c.task with phase := .user} found rfl
        (fun _ => ⟨by simp [Task.exitWork, phase], fun _ mem => mem⟩)
      let resumed := Engine.resumeSyscall {s with external := r.kernel} c
        (Engine.returnFromSyscall c.entry value)
      have frame : Same r.kernel resumed.external := active
      have readyResumed : Files.DeliveryReady resumed.external :=
        (privconst% ProvableZdr.Gate.Proof.Machine.ScheduleRows ProvableZdr.Gate.Proof.ScheduleRows.Kept.ready) kept ready
      exact frame.trans (delivery readyResumed step)
  | executes ip sp =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    split at step <;> try contradiction
    exact delivery ready step
  | restores ctx fp => exact (noRestore _ _ out).elim
  | blocked =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at step
    split at step <;> try contradiction
    split at step
    · cases step
      exact Same.of_tasks rfl
    · split at step <;> try contradiction
      split at step <;> try contradiction
      cases step
      exact (modify_task _ _ Rseq.scheduleRefresh (fun _ => rfl)).trans (Same.of_tasks rfl)
  | exits =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    exact .refl _

/-! ## A switch -/

private abbrev Both (k u : KernelData) : Prop := ScheduleRows.Kept k u ∧ Same k u

private def switchPost (k : KernelData) : Step.Result → Prop
  | .next u _ => Both k u.external
  | _ => True

private theorem keptReady {k u : KernelData} (h : ScheduleRows.Kept k u) (old : Files.DeliveryReady k) :
    Files.DeliveryReady u :=
  (privconst% ProvableZdr.Gate.Proof.Machine.ScheduleRows ProvableZdr.Gate.Proof.ScheduleRows.Kept.ready) h old

private theorem select (k : KernelData) (t : Option Tid) : Both k {k with current := t} :=
  ⟨(privconst% ProvableZdr.Gate.Proof.Machine.ScheduleRows ProvableZdr.Gate.Proof.ScheduleRows.current) k t,
    Same.of_tasks rfl⟩

private theorem deliver {k : KernelData} {s : KernelState} {p t es intr} (h : Both k s.external)
    (old : Files.DeliveryReady k) : switchPost k (Engine.deliverSignals p s t es intr) := by
  cases run : Engine.deliverSignals p s t es intr with
  | next u out =>
    have ready := keptReady h.1 old
    exact ⟨h.1.trans (ScheduleRows.delivery ready run), h.2.trans (delivery ready run)⟩
  | _ => trivial

private theorem kill {k : KernelData} {s : KernelState} {tid pid status} (h : Both k s.external)
    (old : Files.DeliveryReady k) : switchPost k (match
      (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
      | .next u es => if (u.external.task? tid).any (·.exitWork.isSome) then
          .next {u with external.current := some tid} es else .next u es
      | x => x) := by
  cases ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
  | next u es =>
    have ready := keptReady h.1 old
    have both : Both k u.external :=
      ⟨h.1.trans ((privconst% ProvableZdr.Gate.Proof.Machine.ScheduleRows ProvableZdr.Gate.Proof.ScheduleRows.fatal)
        ready ran), h.2.trans (fatal ready ran)⟩
    dsimp only
    split
    · exact ⟨both.1.trans (select _ _).1, both.2.trans (select _ _).2⟩
    · exact both
  | _ => trivial

private theorem set_both (k : KernelData) (id : Tid) (t : Task) {b : Task} (found : k.task? id = some b)
    (eq : ScheduleRows.taskRow b = ScheduleRows.taskRow t) (fault : t.signalFault = b.signalFault)
    (queue : ScheduleRows.TaskQueue b t)
    (phase : ∀ e w, t.phase = .blocked e w → b.phase = .blocked e w := by
      first | exact fun _ _ held => held | exact fun _ _ held => by cases held) : Both k (k.setTask id t) :=
  ⟨(privconst% ProvableZdr.Gate.Proof.Machine.ScheduleRows ProvableZdr.Gate.Proof.ScheduleRows.set_task)
    k id t found eq queue phase,
    set_task k id t found fault⟩

set_option maxHeartbeats 1200000 in
private theorem schedule_post {s : KernelState} (p : Machine.Platform) (t : Tid) (ready : Files.DeliveryReady s.external) :
    switchPost s.external (Engine.schedule p s t) := by
  unfold Engine.schedule
  simp only [Id.run]
  cases ht : s.external.taskAt? t with
  | none => trivial
  | some ref =>
    dsimp only
    have target : s.external.task? t = some ref.task := Option.get_mem ref.present
    by_cases current : (s.external.current == some t) = true
    · rw [ite_eq_left current]
      cases ref.task.phase <;> first | exact ⟨ScheduleRows.Kept.refl _, Same.refl _⟩ | trivial
    rw [ite_eq_right current]
    by_cases busy : (ref.task.phase == .exec && ((s.external.process? ref.task.process).bind (·.groupExit)).isNone &&
      !s.external.onlyThread t ref.task.process) = true
    · rw [ite_eq_left busy]; trivial
    · rw [ite_eq_right busy]
      let finish (k : KernelData) (incoming : Option Machine.ThreadContext)
          (interrupted : Option (BitVec 64 × Syscalls.Errno)) : Step.Result := Id.run do
        let k := {k with current := some t}
        if ref.task.exitWork.isSome then return .next {s with external := k} []
        if let some status := (s.external.process? ref.task.process).bind (·.groupExit) then
          match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) {s with external := k} ref.task.process status [] false with
          | .next next events =>
            if (next.external.task? t).any (·.exitWork.isSome) then
              return .next {next with external.current := some t} events
            return .next next events
          | result => return result
        match incoming with
        | none => return .next {s with external := k} []
        | some context => return Engine.deliverSignals p {context.installUser s with
            external := k.setTask t {ref.task with phase := .user}} t [] interrupted
      have tail (k : KernelData) (kept : Both s.external k) (found : k.task? t = some ref.task) (i j) :
          switchPost s.external (finish k i j) := by
        have selected : Both s.external {k with current := some t} :=
          ⟨kept.1.trans (select k (some t)).1, kept.2.trans (select k (some t)).2⟩
        unfold finish
        simp only [Id.run]
        split
        · exact selected
        · split
          · exact kill (s := {s with external := {k with current := some t}}) selected ready
          · cases i with
            | none => exact selected
            | some c =>
              apply deliver (s := {c.installUser s with external := ({k with current := some t} : KernelData).setTask t {ref.task with phase := .user}}) _ ready
              have step := set_both ({k with current := some t} : KernelData) t {ref.task with phase := .user}
                found rfl rfl ?_
              · exact ⟨selected.1.trans step.1, selected.2.trans step.2⟩
              intro _
              exact ⟨Option.not_isSome_iff_eq_none.mp (by assumption), fun _ mem => mem⟩
      let outgoing (i : Option Machine.ThreadContext) (j : Option (BitVec 64 × Syscalls.Errno)) :
          Step.Result := Id.run do
        let mut kernel := s.external
        if let some current := kernel.current then
          let some task := kernel.task? current | return .reject
          match task.phase with
          | .user =>
            let outgoing := Machine.ThreadContext.capture s
            if outgoing.inShadow then return .reject
            if Machine.debugPending s then return .gap (.feature "a pending debug trap")
            if s.CPL != 3 then return .reject
            kernel := kernel.setTask current { Rseq.scheduleRefresh task with phase := .parked outgoing }
          | .starting _ _ | .exiting _ | .exec => pure ()
          | .parked _ | .syscall _ | .trapped _ | .blocked _ _ | .interrupted _ _ => return .reject
        return finish kernel i j
      have out (i j) : switchPost s.external (outgoing i j) := by
        have parked {tid task} (found : s.external.task? tid = some task) (phase : task.phase = .user) :
            Both s.external (s.external.setTask tid {Rseq.scheduleRefresh task with phase := .parked (Machine.ThreadContext.capture s)}) :=
          set_both _ tid _ found rfl rfl (fun _ => ⟨by simp [Task.exitWork, phase], fun _ mem => mem⟩)
        have still {tid : Tid} (cur : s.external.current = some tid) (new : Task) :
            (s.external.setTask tid new).task? t = some ref.task := by
          rw [task?_setTask, ite_eq_right, target]
          intro eq
          subst tid
          exact current (by simp [cur])
        unfold outgoing
        simp only [Id.run]
        repeat' first
          | exact tail s.external ⟨ScheduleRows.Kept.refl _, Same.refl _⟩ target _ _
          | exact tail _ (parked (by assumption) (by assumption)) (still (by assumption) _) _ _
          | trivial
          | split
      cases ph : ref.task.phase <;> simp only [pure_bind] <;> first
        | trivial
        | exact out none none
        | (rename_i ctx; exact out (some ctx) none)
        | (rename_i entry code; exact out (some (entry.complete code.result)) (some (entry.context.get .rax, code)))
        | (by_cases ext : ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true <;>
           simp only [ext, ite_true] <;> first | trivial | exact out none none)

/-- An accepted switch keeps every saved fault record. -/
theorem schedule {s u : KernelState} {tid es} (ready : Files.DeliveryReady s.external)
    (step : Engine.step P s (.schedule tid) = .next u es) : Same s.external u.external := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  have post := schedule_post P tid ready
  rw [step] at post
  exact post.2

end FaultRows
end ProvableZdr.Gate.Proof.Sub.KfChild
