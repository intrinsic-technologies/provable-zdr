import ProvableZdr.Gate.Contracts.Coverage.KernelFrame
import ProvableZdr.Gate.Contracts.Coverage.KernelWalk
import ProvableZdr.Gate.Proof.Machine.Child
import ProvableZdr.Gate.LinuxLemmas.Syscall

/-! # The reply decision, for PID 1's user context

An accepted `.reply` is the parent notification of an exited child, a pending call's handler
followed by `Engine.completeSyscall`, one stage of an exit, the completion of an `execve`, or the
start of a cloned thread (`reply_cases`). The notification and the completion are walked here
(`Kept.notify`, `Kept.complete`, `complete_live`). `ctxFrame_reply` then needs only the frame of
each handler on the kernel it returns: `Kept s.external r.kernel`. -/

namespace ProvableZdr.Gate.Proof.Coverage
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

local macro "phase_kept" : tactic => `(tactic|
  first | exact PhaseKept.refl _ | exact True.intro | trivial)

/-- A kept kernel step from a source where PID 1 is not selected is a context frame. -/
theorem CtxFrame.of_kept {s u : KernelState} (kept : Kept s.external u.external)
    (other : s.external.current ≠ some pid1) : CtxFrame s u :=
  ⟨fun new found =>
      let ⟨old, was, phase⟩ := kept.saved new found
      ⟨old, was, .inl phase⟩,
    fun selected => (other (kept.selected selected.1)).elim⟩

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

theorem Kept.wake (k : KernelData) (pid : ProcessId) (t : Tid) (signal : Nat) :
    Kept k (k.wakeForSignal pid t signal).1 := by
  unfold KernelData.wakeForSignal
  dsimp only [Id.run, pure, bind]
  repeat' first
    | exact Kept.refl _
    | exact Kept.modifyTask _ _ _ (fun _ => by phase_kept)
    | exact (Kept.modifyProcess _ _ _).trans (Kept.modifyTask _ _ _ (fun _ => by phase_kept))
    | split

/-- Reaping a process retires the exact-PID waits on it; a wait keeps its saved entry. -/
theorem Kept.reap (k : KernelData) (pid : ProcessId) : Kept k (k.reapProcess pid) := by
  refine ⟨?_, id⟩
  intro new found
  simp only [KernelData.reapProcess, KernelData.task?, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_map] at found
  obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
  refine ⟨old, by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using was, ?_⟩
  split
  · rename_i entry wanted address usage blocked
    split
    · exact .inl ⟨_, blocked⟩
    · exact .refl _
  · exact .refl _

private theorem queued_kept {k next : KernelData} {pid a answers remaining}
    (queued : k.queueParentNotification pid a answers = some (next, remaining)) :
    Kept k next := by
  unfold KernelData.queueParentNotification at queued
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at queued
  obtain ⟨child, _, status, _, owner, _, task, _, parent, _, leader, _, packet⟩ := queued
  have done (info : Signal.Info) (dumped : Option Bool) (rest : List Answer) :
      let w := (k.wakeForSignal task.process owner Signal.SIGCHLD).1
      let p := w.modifyProcess task.process fun g => {g with sharedPending := g.sharedPending ++ [info]}
      let n := p.modifyProcess pid fun g => {g with coreDumped := dumped}
      (if (parent.action Signal.SIGCHLD).flags &&& Signal.SA_NOCLDWAIT != 0 then n.reapProcess pid else n, rest) =
        (next, remaining) → Kept k next := by
    dsimp only
    intro eq
    have first := congrArg Prod.fst eq
    dsimp only at first
    have base := ((Kept.wake k task.process owner Signal.SIGCHLD).trans
      (Kept.modifyProcess _ task.process
        fun g => {g with sharedPending := g.sharedPending ++ [info]})).trans
      (Kept.modifyProcess _ pid fun g => {g with coreDumped := dumped})
    split at first <;> rw [← first]
    · exact base.trans (Kept.reap _ _)
    · exact base
  split at packet <;> try simp only [Option.bind_some, Option.some.injEq] at packet
  all_goals first | exact done _ _ _ packet | contradiction | skip
  obtain ⟨_, _, report⟩ := Option.bind_eq_some_iff.mp packet
  split at report <;> first | exact done _ _ _ (Option.some.inj report) | skip
  split at report <;> first | exact done _ _ _ (Option.some.inj report) | contradiction

/-- The idle reply that settles a child's `SIGCHLD`. -/
theorem Kept.notify {k next : KernelData} {answers events}
    (observed : k.notifyParent answers = some (next, events)) : Kept k next := by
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
      exact (queued_kept queued).trans (Kept.same rfl rfl)
    | cons => cases eq

/-! ## The completion of a call -/

private theorem resumed_ready {s : KernelState} {r : Syscalls.Result} {t : Tid}
    (ready : Files.DeliveryReady r.kernel) (c : KernelData.PendingSyscall r.kernel t)
    (context : Machine.ThreadContext) :
    Files.DeliveryReady (Engine.resumeSyscall {s with external := r.kernel} c context).external := by
  refine ⟨ready.root, ?_, ready.actions⟩
  change ((r.kernel.setTask t {c.task with phase := .user}).task? pid1).map _ = _
  rw [task?_setTask]
  split
  · subst t
    have old := ready.init
    rw [show r.kernel.task? pid1 = some c.task from Option.get_mem c.present] at old
    exact old
  · exact ready.init

/-- The completion of a call whose handler has run, from the handler's kernel to the successor.
The handler's kernel has default signal dispositions and a live init, and its outcome is not the
restore of a signal frame. -/
theorem Kept.complete {s u : KernelState} {r : Syscalls.Result} {t es}
    (ready : Files.DeliveryReady r.kernel)
    (kept : ∀ context fp, r.outcome ≠ .restores context fp)
    (ran : Engine.completeSyscall P s t r = .next u es) : Kept r.kernel u.external := by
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
      exact (Kept.setTask_here _ (TaskAt.lookup c.toTaskAt) (by phase_kept)).trans
        (Kept.default_delivery (resumed_ready ready c _) ran)
  | blocked =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran
    · cases ran
      exact Kept.current _ _ (fun none => nomatch none)
    · split at ran <;> try contradiction
      split at ran <;> try contradiction
      cases ran
      exact (Kept.modifyTask _ _ _ (fun _ => by phase_kept)).trans
        (Kept.current _ _ (fun none => nomatch none))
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
    exact Kept.default_delivery ready ran
  | restores context fp => exact (kept context fp out).elim

/-- If PID 1 runs user code after the completion of its own call, it returned from the entry
pending in the handler's kernel: its program counter and flags are that entry completed. -/
theorem complete_live {s u : KernelState} {r : Syscalls.Result} {es}
    (ready : Files.DeliveryReady r.kernel)
    (noRestore : ∀ context fp, r.outcome ≠ .restores context fp)
    (noExec : ∀ entry stack, r.outcome ≠ .executes entry stack)
    (ran : Engine.completeSyscall P s pid1 r = .next u es) (selected : Control.selected u) :
    ∃ task entry v, r.kernel.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      u.RIP = (entry.complete v).RIP ∧ u.RFLAGS = (entry.complete v).RFLAGS := by
  cases out : r.outcome with
  | returns value =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran
    · exact absurd ran ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
    cases caller : r.kernel.pendingSyscall? pid1 with
    | none => simp [caller] at ran
    | some c =>
      simp only [caller] at ran
      have cpu := Kept.default_delivery_cpu (resumed_ready ready c _) ran
      obtain ⟨_, found, phase⟩ := pendingSyscall_lookup c
      exact ⟨c.task, c.entry, value, found, phase, cpu.1, cpu.2⟩
  | blocked =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran
    · cases ran
      exact (Option.some_ne_none pid1 selected.1.symm).elim
    · split at ran <;> try contradiction
      split at ran <;> try contradiction
      cases ran
      exact (Option.some_ne_none pid1 selected.1.symm).elim
  | exits =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    rename_i guard
    cases ran
    have current : r.kernel.current = some pid1 := selected.1
    simp [current] at guard
  | executes entry stack => exact (noExec entry stack out).elim
  | restores context fp => exact (noRestore context fp out).elim

/-! ## The reply decision -/

/-- What a handler must leave on the kernel it returns: PID 1's saved context kept, default signal
dispositions and a live init, and no restore of a signal frame. -/
def Handled (s : KernelState) (r : Syscalls.Result) : Prop :=
  Kept s.external r.kernel ∧ Files.DeliveryReady r.kernel ∧
    ∀ context fp, r.outcome ≠ .restores context fp

/-- An accepted reply is a context frame, given the frame of each handler. PID 1's own calls
never end in `execve`'s outcome. -/
theorem ctxFrame_reply {s u : KernelState} {answers es} (ctx : Pid1Ctx s)
    (seccomp : ∀ tid task, s.external.task? tid = some task → task.seccompFilters = [])
    (step : Engine.step P s (.reply answers) = .next u es)
    (handler : ∀ t (call : KernelData.PendingSyscall s.external t) r,
      s.external.pendingSyscall? t = some call →
      Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
      Handled s r ∧ (t = pid1 → ∀ entry stack, r.outcome ≠ .executes entry stack))
    (exiting : ∀ t task work r, s.external.current = some t → s.external.task? t = some task →
      task.phase = .exiting work →
      Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r →
      Handled s r ∧ (t = pid1 → ∀ entry stack, r.outcome ≠ .executes entry stack))
    (exec : ∀ t task r, s.external.current = some t → s.external.task? t = some task →
      task.phase = .exec →
      Syscalls.runOutcome s.external answers Syscalls.finishExec (Engine.cpuInfo P) = .ok r →
      Handled s r)
    (starting : ∀ t task context address result, s.external.current = some t →
      s.external.task? t = some task → task.phase = .starting context address →
      Syscalls.run s.external answers (Syscalls.Clone.start address) (Engine.cpuInfo P) = .ok result →
      Kept s.external result.kernel ∧ Files.DeliveryReady result.kernel) :
    CtxFrame s u := by
  have completed {t : Tid} {r : Syscalls.Result} (curr : s.external.current = some t)
      (handled : Handled s r) (noExec : t = pid1 → ∀ entry stack, r.outcome ≠ .executes entry stack)
      (done : Engine.completeSyscall P s t r = .next u es) : CtxFrame s u := by
    obtain ⟨kept, ready, noRestore⟩ := handled
    have after := Kept.complete ready noRestore done
    by_cases self : t = pid1
    · subst self
      refine ⟨fun new found =>
        let ⟨old, was, phase⟩ := (kept.trans after).saved new found
        ⟨old, was, .inl phase⟩, ?_⟩
      intro selected
      obtain ⟨task, entry, v, found, phase, rip, flags⟩ :=
        complete_live ready noRestore (noExec rfl) done selected
      obtain ⟨old, was, carried⟩ := kept.saved task found
      rw [phase] at carried
      have carries : Carries old.phase entry :=
        Carries.of_kept (new := .syscall entry) carried (.inl rfl)
      exact ⟨entry.complete v, .inr (.inr ⟨old, entry, v, was, carries, rfl⟩), rip, by rw [flags]⟩
    · exact .of_kept (kept.trans after) (by rw [curr]; exact fun eq => self (Option.some.inj eq))
  rcases reply_cases seccomp step with ⟨idle, next, got, rfl⟩ | ⟨t, curr, branch⟩
  · exact .of_kept (Kept.notify got) (by rw [idle]; exact fun eq => nomatch eq)
  · rcases branch with ⟨call, r, pending, ran, done⟩ | ⟨task, work, r, found, phase, ran, done⟩ |
      ⟨task, r, found, phase, ran, done⟩ | ⟨task, context, address, result, found, phase, ran, done⟩
    · obtain ⟨handled, noExec⟩ := handler t call r pending ran
      exact completed curr handled noExec done
    · obtain ⟨handled, noExec⟩ := exiting t task work r curr found phase ran
      exact completed curr handled noExec done
    · have other : t ≠ pid1 := by
        rintro rfl
        have saved := ctx.2 task found
        rw [phase] at saved
        exact saved
      obtain ⟨kept, ready, noRestore⟩ := exec t task r curr found phase ran
      exact .of_kept (kept.trans (Kept.complete ready noRestore done))
        (by rw [curr]; exact fun eq => other (Option.some.inj eq))
    · have other : t ≠ pid1 := by
        rintro rfl
        have saved := ctx.2 task found
        rw [phase] at saved
        exact saved
      obtain ⟨kept, ready⟩ := starting t task context address result curr found phase ran
      have started : Files.DeliveryReady
          (result.kernel.modifyTask t fun task => {task with phase := .user}) := by
        refine ⟨ready.root, ?_, ready.actions⟩
        rw [task?_modifyTask]
        split
        · rename_i eq
          exact (other eq).elim
        · exact ready.init
      exact .of_kept ((kept.trans (Kept.modifyTask _ _ _ (fun _ => by phase_kept))).trans
          (Kept.default_delivery started done))
        (by rw [curr]; exact fun eq => other (Option.some.inj eq))

end ProvableZdr.Gate.Proof.Coverage
