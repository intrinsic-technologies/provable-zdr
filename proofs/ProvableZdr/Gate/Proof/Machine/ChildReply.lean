import ProvableZdr.Gate.Proof.Machine.ChildKept
import ProvableZdr.Gate.Proof.Files.DefaultDelivery
import ProvableZdr.Gate.LinuxLemmas.Syscall

/-! # The reply decision, for the child fields

An accepted `.reply` is one of five things: the parent notification of an exited child, a pending
syscall's handler followed by `Engine.completeSyscall`, one stage of an exit, the completion of an
`execve`, or the start of a cloned thread. `reply_cases` names the branch. `ChildKept.complete`
frames the completion, which is the same for every handler: it returns the caller to user mode
and delivers its signals, or deselects a blocked or exiting caller. What remains of a reply is
then the effect of its handler alone, on the kernel it returns (`ReplyEffect`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

local macro "task_keeps" : tactic => `(tactic|
  first
  | exact TaskKeeps.refl _
  | exact ⟨rfl, rfl, fun _ pending => pending, fun _ waits => waits, by
      first | exact fun none => none | exact fun _ => rfl⟩
  | exact ⟨rfl, rfl, fun _ pending => Task.Phase.noConfusion pending, fun _ waits => by
      rcases waits with ⟨_, waits⟩ | ⟨_, waits⟩ <;> exact Task.Phase.noConfusion waits, by
      first | exact fun none => none | exact fun _ => rfl⟩)

/-- The branch an accepted reply takes. `quiet` is the `seccomp` field: with no filter installed
the verdict on every pending call is to run it. -/
theorem reply_cases {s u : KernelState} {answers es}
    (quiet : ∀ tid task, s.external.task? tid = some task → task.seccompFilters = [])
    (step : Engine.step P s (.reply answers) = .next u es) :
    (s.external.current = none ∧
      ∃ next, s.external.notifyParent answers = some (next, es) ∧ u = {s with external := next}) ∨
    ∃ t, s.external.current = some t ∧
      ((∃ (call : KernelData.PendingSyscall s.external t) (r : Syscalls.Result),
          s.external.pendingSyscall? t = some call ∧
          Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
            (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r ∧
          Engine.completeSyscall P s t r = .next u es) ∨
       (∃ task work r, s.external.task? t = some task ∧ task.phase = .exiting work ∧
          Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) =
            .ok r ∧
          Engine.completeSyscall P s t r = .next u es) ∨
       (∃ task r, s.external.task? t = some task ∧ task.phase = .exec ∧
          Syscalls.runOutcome s.external answers Syscalls.finishExec (Engine.cpuInfo P) = .ok r ∧
          Engine.completeSyscall P s t r = .next u es) ∨
       (∃ task context address result, s.external.task? t = some task ∧
          task.phase = .starting context address ∧
          Syscalls.run s.external answers (Syscalls.Clone.start address) (Engine.cpuInfo P) =
            .ok result ∧
          Engine.deliverSignals P {context.installUser s with
            external := result.kernel.modifyTask t fun task => {task with phase := .user}} t
            result.events = .next u es)) := by
  cases curr : s.external.current with
  | none =>
    left
    refine ⟨rfl, ?_⟩
    by_cases notifying : s.external.notifyingChild.isSome = true
    · simp only [Engine.step, curr, Option.isNone_none, notifying, Bool.true_and, ite_true] at step
      split at step
      · rename_i next events got
        cases step
        exact ⟨next, got, rfl⟩
      · contradiction
    · simp [Engine.step, curr, notifying] at step
  | some t =>
    right
    refine ⟨t, rfl, ?_⟩
    cases pending : s.external.pendingSyscall? t with
    | some call =>
      left
      have verdict : Engine.seccompVerdict s.external call = .allow := by
        have filters := quiet t call.task (TaskAt.lookup call.toTaskAt)
        simp [Engine.seccompVerdict, filters]
      simp only [Engine.step, curr, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
        ite_false, pending, Engine.replySyscall, verdict] at step
      cases ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
          (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) with
      | error stop => rw [ran] at step; cases stop <;> contradiction
      | ok r =>
        rw [ran] at step
        exact ⟨call, r, (by first | assumption | rfl), (by first | assumption | rfl), step⟩
    | none =>
      right
      simp only [Engine.step, curr, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
        ite_false, pending] at step
      cases found : s.external.task? t with
      | none => simp [found] at step
      | some task =>
        cases phase : task.phase with
        | exiting work =>
          left
          simp only [found, Option.map_some, phase] at step
          cases ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work)
              (Engine.cpuInfo P) with
          | error stop => rw [ran] at step; cases stop <;> contradiction
          | ok r => rw [ran] at step; exact ⟨task, work, r, (by first | assumption | rfl), (by first | assumption | rfl), (by first | assumption | rfl), step⟩
        | exec =>
          right; left
          simp only [found, Option.map_some, phase] at step
          cases ran : Syscalls.runOutcome s.external answers Syscalls.finishExec
              (Engine.cpuInfo P) with
          | error stop => rw [ran] at step; cases stop <;> contradiction
          | ok r => rw [ran] at step; exact ⟨task, r, (by first | assumption | rfl), (by first | assumption | rfl), (by first | assumption | rfl), step⟩
        | starting context address =>
          right; right
          simp only [found, Option.map_some, phase] at step
          cases ran : Syscalls.run s.external answers (Syscalls.Clone.start address)
              (Engine.cpuInfo P) with
          | error stop => rw [ran] at step; cases stop <;> contradiction
          | ok result =>
            rw [ran] at step
            simp only [Rseq.guardTransition] at step
            split at step
            · exact ⟨task, context, address, result, (by first | assumption | rfl), (by first | assumption | rfl), (by first | assumption | rfl), step⟩
            · contradiction
        | user | parked _ | syscall _ | blocked _ _ | interrupted _ _ | trapped _ =>
          simp [found, phase] at step

/-! ## The parent notification -/

theorem ChildKept.wake (k : KernelData) (pid : ProcessId) (t : Tid) (signal : Nat) :
    ChildKept k (k.wakeForSignal pid t signal).1 := by
  unfold KernelData.wakeForSignal
  dsimp only [Id.run, pure, bind]
  repeat' first
    | exact ChildKept.refl _
    | exact ChildKept.modifyTask _ _ _ (fun _ => by task_keeps)
    | exact (ChildKept.modifyProcess _ _ _).trans (ChildKept.modifyTask _ _ _ (fun _ => by task_keeps))
    | split

/-- Reaping a process retires the exact-PID waits on it; a wait keeps its saved entry. -/
theorem ChildKept.reap (k : KernelData) (pid : ProcessId) : ChildKept k (k.reapProcess pid) := by
  refine ⟨fun _ => rfl, .refl _, .refl _, ?_, fun _ _ _ _ _ selected => selected⟩
  intro tid new found
  simp only [KernelData.reapProcess, KernelData.task?, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_map] at found
  obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
  refine ⟨old, by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using was, ?_⟩
  split
  · rename_i entry wanted address usage blocked
    split
    · refine ⟨rfl, rfl, fun _ pending => Task.Phase.noConfusion pending, fun e waits => ?_,
        fun none => none⟩
      rcases waits with ⟨_, waits⟩ | ⟨_, waits⟩
      · cases waits; exact .inl ⟨_, blocked⟩
      · exact Task.Phase.noConfusion waits
    · exact .refl _
  · exact .refl _

private theorem queued_kept {k next : KernelData} {pid a answers remaining}
    (queued : k.queueParentNotification pid a answers = some (next, remaining)) :
    ChildKept k next := by
  unfold KernelData.queueParentNotification at queued
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at queued
  obtain ⟨child, _, status, _, owner, _, task, _, parent, _, leader, _, packet⟩ := queued
  have done (info : Signal.Info) (dumped : Option Bool) (rest : List Answer) :
      let w := (k.wakeForSignal task.process owner Signal.SIGCHLD).1
      let p := w.modifyProcess task.process fun g => {g with sharedPending := g.sharedPending ++ [info]}
      let n := p.modifyProcess pid fun g => {g with coreDumped := dumped}
      (if (parent.action Signal.SIGCHLD).flags &&& Signal.SA_NOCLDWAIT != 0 then n.reapProcess pid else n, rest) =
        (next, remaining) → ChildKept k next := by
    dsimp only
    intro eq
    have first := congrArg Prod.fst eq
    dsimp only at first
    have base := ((ChildKept.wake k task.process owner Signal.SIGCHLD).trans
      (ChildKept.modifyProcess _ task.process
        fun g => {g with sharedPending := g.sharedPending ++ [info]})).trans
      (ChildKept.modifyProcess _ pid fun g => {g with coreDumped := dumped})
    split at first <;> rw [← first]
    · exact base.trans (ChildKept.reap _ _)
    · exact base
  split at packet <;> try simp only [Option.bind_some, Option.some.injEq] at packet
  all_goals first | exact done _ _ _ packet | contradiction | skip
  obtain ⟨_, _, report⟩ := Option.bind_eq_some_iff.mp packet
  split at report <;> first | exact done _ _ _ (Option.some.inj report) | skip
  split at report <;> first | exact done _ _ _ (Option.some.inj report) | contradiction

/-- The idle reply that settles a child's `SIGCHLD`: it wakes the parent, queues the signal,
records the dump flag and, under `SA_NOCLDWAIT`, reaps the child. -/
theorem ChildKept.notify {k next : KernelData} {answers events}
    (observed : k.notifyParent answers = some (next, events)) : ChildKept k next := by
  unfold KernelData.notifyParent at observed
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at observed
  obtain ⟨pid, _, status, _, packet⟩ := observed
  cases answers with
  | nil => cases packet
  | cons answer rest =>
    simp only [Option.bind_eq_some_iff] at packet
    obtain ⟨allocated, _, ⟨after, tail⟩, queued, eq⟩ := packet
    cases tail with
    | nil =>
      obtain rfl : ({after with notifyingChild := none} : KernelData) = next :=
        congrArg Prod.fst (Option.some.inj eq)
      exact (queued_kept queued).trans (ChildKept.same rfl rfl rfl rfl rfl)
    | cons => cases eq

/-- The completion of a call whose handler has run: the frame from the handler's kernel to the
successor. The handler's kernel has default signal dispositions and a live init, and its outcome
is not the restore of a signal frame (`rt_sigreturn` is on no list). -/
theorem ChildKept.complete {s u : KernelState} {r : Syscalls.Result} {t es}
    (ready : Files.DeliveryReady r.kernel)
    (kept : ∀ context fp, r.outcome ≠ .restores context fp)
    (ran : Engine.completeSyscall P s t r = .next u es) : ChildKept r.kernel u.external := by
  cases out : r.outcome with
  | returns value =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran
    · exact absurd ran ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
    cases caller : r.kernel.pendingSyscall? t with
    | none => simp [caller] at ran
    | some c =>
      simp only [caller] at ran
      let resumed := Engine.resumeSyscall {s with external := r.kernel} c
        (Engine.returnFromSyscall c.entry value)
      have active : Files.DeliveryReady resumed.external := by
        refine ⟨ready.root, ?_, ready.actions⟩
        change ((r.kernel.setTask t {c.task with phase := .user}).task? pid1).map _ = _
        rw [task?_setTask]
        split
        · subst t
          have old := ready.init
          rw [show r.kernel.task? pid1 = some c.task from Option.get_mem c.present] at old
          exact old
        · exact ready.init
      exact (ChildKept.setTask_here _ (TaskAt.lookup c.toTaskAt) (by task_keeps)).trans
        (ChildKept.default_delivery active ran)
  | blocked =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran
    · cases ran
      exact ChildKept.current _ _ (fun _ _ _ _ _ none => nomatch none)
    · split at ran <;> try contradiction
      split at ran <;> try contradiction
      cases ran
      exact (ChildKept.modifyTask _ _ _ (fun _ => by task_keeps)).trans
        (ChildKept.current _ _ (fun _ _ _ _ _ none => nomatch none))
  | exits =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    cases ran
    exact .refl _
  | executes entry stack =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    exact ChildKept.default_delivery ready ran
  | restores context fp => exact (kept context fp out).elim

/-- What a reply's handler must leave for the two fields: both hold on the kernel it returns,
whose signal dispositions are still default and whose init is alive. -/
structure ReplyEffect (s : KernelState) (r : Syscalls.Result) : Prop where
  gate : ChildGateCalls {s with external := r.kernel}
  fds : ChildFdTables {s with external := r.kernel}
  rseq : NoRseq {s with external := r.kernel}
  ready : Files.DeliveryReady r.kernel
  kept : ∀ context fp, r.outcome ≠ .restores context fp

/-- The handlers that neither create a task or a descriptor nor replace an address space leave
this relation: `ChildKept`, except that the caller may now be blocked on the entry it had
pending. -/
structure ChildReplied (k u : KernelData) : Prop where
  exe : ∀ id, (u.space? id).bind (·.executable) = (k.space? id).bind (·.executable)
  tables : TablesKept k u
  files : FilesKept k u
  tasks : ∀ tid new, u.task? tid = some new → ∃ old, k.task? tid = some old ∧
    new.space = old.space ∧ new.fileTable = old.fileTable ∧
    (∀ entry, new.phase = .syscall entry →
      old.phase = .syscall entry ∧ (u.current = some tid → k.current = some tid)) ∧
    (∀ entry, ChildWaiting new.phase entry →
      ChildWaiting old.phase entry ∨ (old.phase = .syscall entry ∧ k.current = some tid)) ∧
    (old.rseq = none → new.rseq = none)

theorem ChildKept.replied {k u : KernelData} (kept : ChildKept k u) : ChildReplied k u := by
  refine ⟨kept.exe, kept.tables, kept.files, ?_⟩
  intro tid new found
  obtain ⟨old, was, space, table, calls, waits, unregistered⟩ := kept.tasks tid new found
  exact ⟨old, was, space, table,
    fun entry pending => ⟨calls entry pending, kept.called tid new entry found pending⟩,
    fun entry waiting => .inl (waits entry waiting), unregistered⟩

/-- No task gains an rseq registration across a handler that leaves `ChildReplied`. -/
theorem NoRseq.of_replied {s u : KernelState} (old : NoRseq s)
    (replied : ChildReplied s.external u.external) : NoRseq u := by
  intro tid new found
  obtain ⟨prev, was, _, _, _, _, unregistered⟩ := replied.tasks tid new found
  exact unregistered (old tid prev was)

theorem ChildGateCalls.of_replied {s u : KernelState} (old : ChildGateCalls s)
    (replied : ChildReplied s.external u.external) : ChildGateCalls u := by
  refine ⟨?_, ?_, old.init_of_task (fun new found =>
    let ⟨prev, was, space, _⟩ := replied.tasks pid1 new found
    ⟨prev, was, childExecutable_of_task replied.exe found was space⟩),
    replied.files.execs old.noExec⟩
  · intro tid child ref gate
    obtain ⟨selected, found, pending⟩ := pendingSyscall_lookup ref
    obtain ⟨prev, was, space, _, calls, _⟩ := replied.tasks tid ref.task found
    rw [childExecutable_of_task replied.exe found was space] at gate
    obtain ⟨before, current⟩ := calls _ pending
    obtain ⟨prior, _, _, entry⟩ := pendingSyscall?_of (current selected) was before
    exact entry ▸ old.pending tid child prior gate
  · intro tid new entry child found waits gate
    obtain ⟨prev, was, space, _, _, keeps, _⟩ := replied.tasks tid new found
    rw [childExecutable_of_task replied.exe found was space] at gate
    rcases keeps entry waits with waited | ⟨pending, current⟩
    · exact old.waiting tid prev entry child was waited gate
    · obtain ⟨prior, _, _, same⟩ := pendingSyscall?_of current was pending
      exact same ▸ old.pending tid child prior gate

theorem ChildFdTables.of_replied {s u : KernelState} (old : ChildFdTables s)
    (replied : ChildReplied s.external u.external) : ChildFdTables u :=
  old.of_tasks replied.exe replied.tables replied.files (fun tid new found =>
    let ⟨prev, was, space, table, _⟩ := replied.tasks tid new found
    ⟨prev, was, space, table⟩)

/-- The effect of a handler that satisfies `ChildReplied`. -/
theorem ReplyEffect.of_replied {s : KernelState} {r : Syscalls.Result} (gate : ChildGateCalls s)
    (fds : ChildFdTables s) (rseq : NoRseq s) (replied : ChildReplied s.external r.kernel)
    (ready : Files.DeliveryReady r.kernel)
    (kept : ∀ context fp, r.outcome ≠ .restores context fp) : ReplyEffect s r :=
  ⟨gate.of_replied (u := {s with external := r.kernel}) replied,
    fds.of_replied (u := {s with external := r.kernel}) replied,
    rseq.of_replied (u := {s with external := r.kernel}) replied, ready, kept⟩

/-- Both fields across an accepted reply, from the effect of each branch. -/
theorem reply_fields {s u : KernelState} {answers es}
    (quiet : ∀ tid task, s.external.task? tid = some task → task.seccompFilters = [])
    (step : Engine.step P s (.reply answers) = .next u es)
    (notify : ∀ next, s.external.current = none →
      s.external.notifyParent answers = some (next, es) →
      ChildGateCalls {s with external := next} ∧ ChildFdTables {s with external := next} ∧
        NoRseq {s with external := next})
    (handler : ∀ t (call : KernelData.PendingSyscall s.external t) r,
      s.external.pendingSyscall? t = some call →
      Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
      ReplyEffect s r)
    (exiting : ∀ t task work r, s.external.current = some t → s.external.task? t = some task →
      task.phase = .exiting work →
      Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r →
      ReplyEffect s r)
    (exec : ∀ t task r, s.external.current = some t → s.external.task? t = some task →
      task.phase = .exec →
      Syscalls.runOutcome s.external answers Syscalls.finishExec (Engine.cpuInfo P) = .ok r →
      ReplyEffect s r)
    (starting : ∀ t task context address result, s.external.current = some t →
      s.external.task? t = some task → task.phase = .starting context address →
      Syscalls.run s.external answers (Syscalls.Clone.start address) (Engine.cpuInfo P) =
        .ok result →
      ReplyEffect s ⟨.returns 0,
        result.kernel.modifyTask t fun task => {task with phase := .user}, result.events⟩) :
    ChildGateCalls u ∧ ChildFdTables u ∧ NoRseq u := by
  have finish {t r} (effect : ReplyEffect s r)
      (done : Engine.completeSyscall P s t r = .next u es) :
      ChildGateCalls u ∧ ChildFdTables u ∧ NoRseq u := by
    have frame := ChildKept.complete effect.ready effect.kept done
    exact ⟨effect.gate.of_frame (s := {s with external := r.kernel}) frame,
      effect.fds.of_frame (s := {s with external := r.kernel}) frame,
      effect.rseq.of_frame (s := {s with external := r.kernel}) frame⟩
  rcases reply_cases quiet step with ⟨idle, next, got, rfl⟩ |
    ⟨t, current, ⟨call, r, pending, ran, done⟩ | ⟨task, work, r, found, phase, ran, done⟩ |
      ⟨task, r, found, phase, ran, done⟩ | ⟨task, context, address, result, found, phase, ran, done⟩⟩
  · exact notify next idle got
  · exact finish (handler t call r pending ran) done
  · exact finish (exiting t task work r current found phase ran) done
  · exact finish (exec t task r current found phase ran) done
  · have effect := starting t task context address result current found phase ran
    have frame := ChildKept.default_delivery
      (s := {context.installUser s with
        external := result.kernel.modifyTask t fun task => {task with phase := .user}})
      effect.ready done
    exact ⟨effect.gate.of_frame
        (s := {s with external := result.kernel.modifyTask t fun task => {task with phase := .user}})
        frame,
      effect.fds.of_frame
        (s := {s with external := result.kernel.modifyTask t fun task => {task with phase := .user}})
        frame,
      effect.rseq.of_frame
        (s := {s with external := result.kernel.modifyTask t fun task => {task with phase := .user}})
        frame⟩

end ProvableZdr.Gate.Proof
