import ProvableZdr.Gate.Proof.Machine.ChildWalk
import ProvableZdr.Gate.Contracts.Coverage.BlockedWait
import ProvableZdr.Gate.Proof.Machine.RunTrap
import ProvableZdr.Gate.Proof.Machine.ScheduleQueues
import ProvableZdr.Gate.Proof.Files.Schedule
import ProvableZdr.Gate.Proof.Invariant.TimerSignalView
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs

namespace ScheduleRows

def taskRow (t : Task) := (t.process, t.seccompFilters, t.blockedSignals)
def groupRow (p : Process) := (p.signalActions, p.parentThread)

/-- The identities and security settings read while delivering signals during a switch. -/
structure Kept (k u : KernelData) : Prop where
  root : u.hostFacts.nestedPidNamespace = k.hostFacts.nestedPidNamespace
  tasks : ∀ id, (u.task? id).map taskRow = (k.task? id).map taskRow
  groups : ∀ id, (u.process? id).map groupRow = (k.process? id).map groupRow

  queues : ActiveQueues k u
  waits : Coverage.WaitsKept k u
  tables : u.fileTables = k.fileTables
  opened : u.openFiles = k.openFiles

theorem Kept.refl (k) : Kept k k := ⟨rfl, fun _ => rfl, fun _ => rfl, .same rfl rfl, .same rfl, rfl, rfl⟩

theorem Kept.trans {k v u} (a : Kept k v) (b : Kept v u) : Kept k u :=
  ⟨b.root.trans a.root, fun id => (b.tasks id).trans (a.tasks id),
    fun id => (b.groups id).trans (a.groups id), a.queues.trans b.queues, a.waits.trans b.waits,
    b.tables.trans a.tables, b.opened.trans a.opened⟩

private theorem modify_task (k : KernelData) (id f) (eq : ∀ t, taskRow (f t) = taskRow t)
    (queue : ∀ t, TaskQueue t (f t) := by first
      | exact fun _ active => ⟨active, fun _ mem => mem⟩
      | exact fun _ active => by cases active)
    (phase : ∀ t e w, (f t).phase = .blocked e w → t.phase = .blocked e w := by
      first | exact fun _ _ _ held => held | exact fun _ _ _ held => by cases held) :
    Kept k (k.modifyTask id f) := by
  refine ⟨rfl, ?_, fun _ => rfl, .modifyTask k id f queue, .modifyTask k id f phase, rfl, rfl⟩
  intro q
  rw [task?_modifyTask]
  split
  · subst q
    simp only [Option.map_map, Function.comp_def, eq]
  · rfl

private theorem set_task (k : KernelData) (id : Tid) (t : Task)
    {b : Task} (found : k.task? id = some b) (eq : taskRow b = taskRow t)
    (queue : TaskQueue b t)
    (phase : ∀ e w, t.phase = .blocked e w → b.phase = .blocked e w := by
      first | exact fun _ _ held => held | exact fun _ _ held => by cases held) : Kept k (k.setTask id t) := by
  refine ⟨rfl, ?_, fun _ => rfl, .setTask k id t found queue, .setTask found phase, rfl, rfl⟩
  intro q
  rw [task?_setTask]
  split
  · subst q; simp only [found, Option.map_some, eq]
  · rfl

private theorem modify_group (k : KernelData) (id f) (eq : ∀ g, groupRow (f g) = groupRow g)
    (queue : ∀ g, GroupQueue g (f g) := by first
      | exact fun _ active => ⟨active, rfl, fun _ mem => mem⟩
      | exact fun _ active => by cases active) :
    Kept k (k.modifyProcess id f) := by
  refine ⟨rfl, fun _ => rfl, ?_, .modifyGroup k id f queue, .same rfl, rfl, rfl⟩
  intro q
  simp only [KernelData.modifyProcess, KernelData.process?, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_modify]
  split
  · rename_i same
    obtain rfl : id = q := (privconst% ProvableZdr.Gate.Proof.MachineProcsGroupExit ProvableZdr.Gate.Proof.Procs.groupEq') same
    simp only [Option.map_map, Function.comp_def, eq]
  · rfl

private theorem current (k : KernelData) (t : Option Tid) : Kept k {k with current := t} :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, .same rfl rfl, .same rfl, rfl, rfl⟩

private theorem pending (k : KernelData) (x) : Kept k {k with pendingExecs := x} :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, .same rfl rfl, .same rfl, rfl, rfl⟩

/-- A staged group exit can change pending signals and task phases at several rows. -/
theorem group_exit (k : KernelData) (pid proc status members) :
    Kept k (VM.startGroupExitMembers k pid proc status members) := by
  unfold VM.startGroupExitMembers
  apply Kept.trans _ (current _ _)
  apply List.foldlRecOn (motive := Kept k)
  · exact (pending _ _).trans (modify_group _ _ _ (fun _ => rfl))
  · rintro v prior ⟨tid, task⟩ _
    have retarget := Procs.retarget_invariant (Kept k)
      (fun v id h => h.trans (modify_task v id _ (fun _ => rfl))) v tid task (~~~task.blockedSignals) prior
    unfold Syscalls.Exit.beginThread
    simp only [Id.run]
    split
    · exact prior
    · repeat' first
        | exact retarget.trans (modify_task _ _ _ (fun _ => rfl))
        | (refine Kept.trans ?_ (modify_group _ _ _ (fun _ => rfl) ?_); rotate_left
           intro g active; cases prior : g.groupExit <;> simp [prior] at active)
        | split

theorem Kept.actions {k u} (h : Kept k u) (old : Files.defaultActions k) :
    Files.defaultActions u := by
  intro id g got signal
  have group := h.groups id
  rw [got, Option.map_some] at group
  obtain ⟨prior, found, same⟩ := Option.map_eq_some_iff.mp group.symm
  have acts := congrArg Prod.fst same
  change prior.signalActions = g.signalActions at acts
  simpa only [Process.action, acts] using old id prior found signal

theorem Kept.filters {k u} (h : Kept k u)
    (empty : ∀ id t, k.task? id = some t → t.seccompFilters = []) :
    ∀ id t, u.task? id = some t → t.seccompFilters = [] := by
  intro id t got
  have task := h.tasks id
  rw [got, Option.map_some] at task
  obtain ⟨prior, found, same⟩ := Option.map_eq_some_iff.mp task.symm
  exact (congrArg (fun x => x.2.1) same).symm.trans (empty _ _ found)

theorem Kept.unblocked {s u : KernelState} (h : Kept s.external u.external)
    (old : MachineSignals.NoTaskBlocksSigkill s) : MachineSignals.NoTaskBlocksSigkill u := by
  intro id task found
  have row := h.tasks id
  rw [found, Option.map_some] at row
  obtain ⟨prior, was, same⟩ := Option.map_eq_some_iff.mp row.symm
  have mask := congrArg (fun x => x.2.2) same
  change prior.blockedSignals = task.blockedSignals at mask
  rw [← mask]
  exact old _ _ was

private theorem Kept.ready {k u} (h : Kept k u) (old : Files.DeliveryReady k) :
    Files.DeliveryReady u := by
  have init := congrArg (Option.map Prod.fst) (h.tasks pid1)
  simp only [Option.map_map, Function.comp_def, taskRow] at init
  exact ⟨h.root.trans old.root, init.trans old.init, h.actions old.actions⟩

private theorem fatal {s u : KernelState} {pid status es out}
    (ready : Files.DeliveryReady s.external)
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es false = .next u out) :
    Kept s.external u.external := by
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

private theorem dequeue {k : KernelData} {id t} (found : k.task? id = some t) (info : Signal.Info) :
    Kept k (Files.dequeueSignal k id t info) := by
  unfold Files.dequeueSignal
  refine Kept.trans ?_ (modify_task _ _ _ (fun _ => rfl))
  split
  · exact set_task _ _ _ found rfl (fun active => ⟨active, List.erase_subset⟩)
  · exact modify_group _ _ _ (fun _ => rfl) (fun _ active => ⟨active, rfl, List.erase_subset⟩)

private theorem finish_frame {s u : KernelState} {es out interrupted}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery) s es interrupted = .next u out) :
    Kept s.external u.external := by
  rw [Files.finish_signal_eq] at ran
  cases interrupted with
  | none => cases ran; exact .refl _
  | some v => obtain ⟨_,_⟩ := v; cases ran; exact .refl _

private theorem finish_wake {s u : KernelState} {t es out interrupted}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      {s with external := if (s.external.task? t).any (·.sharedSignalWake) then
        s.external.modifyTask t fun task => {task with sharedSignalWake := false} else s.external}
      es interrupted = .next u out) : Kept s.external u.external := by
  split at ran
  · exact (modify_task _ t (fun task => {task with sharedSignalWake := false}) (fun _ => rfl)).trans (finish_frame ran)
  · exact finish_frame ran

/-- An accepted pending-signal delivery pass returns, drops a signal,
or calls the fatal exit path. Dequeuing the signal preserves the root
namespace, the init task's group and the installed signal dispositions. -/
private theorem delivery_up_to_frame {p : Machine.Platform} (fuel : Nat) {s u : KernelState} {t es out intr growth}
    (ready : Files.DeliveryReady s.external)
    (ran : Engine.deliverSignalsUpTo p fuel s t es intr growth = .next u out) : Kept s.external u.external := by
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
    have next := prior.ready ready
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


private theorem refresh {s u : KernelState} {tid es out}
    (step : Rseq.onUserReturn tid (.next s es) = .next u out) : Kept s.external u.external := by
  simp only [Rseq.onUserReturn] at step
  cases checked : Rseq.refreshIfNotified s.external tid with
  | error stop => rw [checked] at step; cases stop <;> contradiction
  | ok k =>
    rw [checked] at step
    cases step
    unfold Rseq.refreshIfNotified at checked
    split at checked
    · apply Files.refresh_relation Kept Kept.refl Kept.trans _ _ _ checked
      · intro k u addr bytes ok
        have frame := (Contracts.Attempt.copyToUser_frame ok).1
        exact ⟨congrArg (fun x => x.2.1) (Timerfd.signalView_copy ok),
          fun _ => by simp only [KernelData.task?, frame.tasks],
          fun _ => by simp only [KernelData.process?, frame.processes], .same frame.tasks frame.processes, .same frame.tasks,
          (Quiet.copy ok).tables, frame.openFiles⟩
      · exact fun _ _ => modify_task _ _ _ (fun _ => rfl)
      · exact fun _ _ => modify_task _ _ _ (fun _ => rfl)
    · cases checked; exact .refl _

private theorem with_refresh {s u : KernelState} {tid out} {result : Step.Result}
    (run : Rseq.onUserReturn tid result = .next u out)
    (preserve : ∀ {v es}, result = .next v es → Kept s.external v.external) : Kept s.external u.external := by
  cases result with
  | next v es => exact (preserve rfl).trans (refresh run)
  | _ => cases run

/-- Signal delivery with default dispositions also includes the subsequent
rseq user-memory refresh. -/
theorem delivery {p : Machine.Platform} {s u : KernelState} {t es out intr growth}
    (ready : Files.DeliveryReady s.external)
    (ran : Engine.deliverSignals p s t es intr growth = .next u out) : Kept s.external u.external := by
  unfold Engine.deliverSignals at ran
  apply with_refresh ran
  intro v emitted dispatch
  split at dispatch
  · split at dispatch <;> first | exact delivery_up_to_frame _ ready dispatch | exact finish_frame dispatch
  · exact finish_frame dispatch


/-- Completing a call can schedule a restartable sequence or deliver pending
signals. The signal disposition, seccomp and queue relations start at the
kernel produced by the syscall handler. -/
theorem complete {p s u t es} {r : Syscalls.Result} (ready : Files.DeliveryReady r.kernel)
    (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp)
    (step : Engine.completeSyscall p s t r = .next u es) : Kept r.kernel u.external := by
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
        (fun _ => ⟨by simp [Task.exitWork, phase], fun _ mem => mem⟩)
      let resumed := Engine.resumeSyscall {s with external := r.kernel} c
        (Engine.returnFromSyscall c.entry value)
      have frame : Kept r.kernel resumed.external := active
      exact frame.trans (delivery (frame.ready ready) step)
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
      exact current _ _
    · split at step <;> try contradiction
      split at step <;> try contradiction
      cases step
      exact (modify_task _ _ Rseq.scheduleRefresh (fun _ => rfl)).trans (current _ _)
  | exits =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    exact .refl _

private def switchPost (k : KernelData) : Step.Result → Prop
  | .next u _ => Kept k u.external
  | _ => True

private theorem deliver {k : KernelData} {s : KernelState} {p t es intr} (h : Kept k s.external)
    (old : Files.DeliveryReady k) : switchPost k (Engine.deliverSignals p s t es intr) := by
  cases run : Engine.deliverSignals p s t es intr with
  | next u out => exact h.trans (delivery (h.ready old) run)
  | _ => trivial

private theorem kill {k : KernelData} {s : KernelState} {tid pid status} (h : Kept k s.external)
    (old : Files.DeliveryReady k) : switchPost k (match
      (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
      | .next u es => if (u.external.task? tid).any (·.exitWork.isSome) then
          .next {u with external.current := some tid} es else .next u es
      | x => x) := by
  cases ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
  | next u es =>
    have ready := h.ready old
    have kept := h.trans (fatal ready ran)
    dsimp only
    split
    · exact kept.trans (current _ _)
    · exact kept
  | _ => trivial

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
      cases ref.task.phase <;> first | exact Kept.refl _ | trivial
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
      have tail (k : KernelData) (kept : Kept s.external k) (found : k.task? t = some ref.task) (i j) : switchPost s.external (finish k i j) := by
        have selected := kept.trans (ScheduleRows.current _ (some t))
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
              apply selected.trans (set_task _ _ {ref.task with phase := .user} found rfl ?_)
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
            Kept s.external (s.external.setTask tid {Rseq.scheduleRefresh task with phase := .parked (Machine.ThreadContext.capture s)}) :=
          set_task _ tid _ found rfl (fun _ => ⟨by simp [Task.exitWork, phase], fun _ mem => mem⟩)
        have still {tid : Tid} (cur : s.external.current = some tid) (new : Task) :
            (s.external.setTask tid new).task? t = some ref.task := by
          rw [task?_setTask, ite_eq_right, target]
          intro eq
          subst tid
          exact current (by simp [cur])
        unfold outgoing
        simp only [Id.run]
        repeat' first | exact tail _ (.refl _) target _ _ | exact tail _ (parked (by assumption) (by assumption)) (still (by assumption) _) _ _ | trivial | split
      cases ph : ref.task.phase <;> simp only [pure_bind] <;> first
        | trivial
        | exact out none none
        | (rename_i ctx; exact out (some ctx) none)
        | (rename_i entry code; exact out (some (entry.complete code.result)) (some (entry.context.get .rax, code)))
        | (by_cases ext : ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true <;>
           simp only [ext, ite_true] <;> first | trivial | exact out none none)

/-- An accepted switch preserves the process and security settings at each table key,
including the rows of tasks other than the selected task. -/
theorem schedule {s u : KernelState} {tid es} (ready : Files.DeliveryReady s.external)
    (step : Engine.step P s (.schedule tid) = .next u es) : Kept s.external u.external := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  have post := schedule_post P tid ready
  rw [step] at post
  exact post

end ScheduleRows
end ProvableZdr.Gate.Proof
