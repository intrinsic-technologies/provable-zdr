import ProvableZdr.Gate.Proof.Machine.BlockedSend
import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps
import ProvableZdr.Gate.Proof.Machine.ProcessKill
import ProvableZdr.Gate.Proof.Machine.ProcessClock
import ProvableZdr.Gate.Proof.Machine.ProcessIoctl
import ProvableZdr.Gate.Proof.Files.RandomTables
import ProvableZdr.Gate.Proof.Files.Reply

namespace ProvableZdr.Gate.Proof.CallPolicy
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

private theorem forkWaits {k u : KernelData} (frame : ForkRows.Frame k u) : Coverage.WaitsKept k u := by
  cases frame with
  | unchanged => exact .refl _
  | allocated _ _ _ _ rows =>
    rintro q entry wait ⟨t, got, blocked⟩
    rw [rows.task?_eq] at got
    split at got
    · cases got
      obtain ⟨_, parked⟩ := rows.parked
      rw [parked] at blocked
      contradiction
    · split at got
      · obtain ⟨v, was, rfl⟩ := Option.map_eq_some_iff.mp got
        exact ⟨v, was, blocked⟩
      · exact ⟨t, got, blocked⟩

private theorem pipeDispatchTasks {k raw answers cpu r}
    (ran : Syscalls.execute k 293 raw answers cpu = .ok r) : r.kernel.tasks = k.tasks := by
  have which : catalog.lookup 293 = some (Handler.returning fun raw =>
    growingStacks (Pipe.create raw.arg1 (raw.arg2.setWidth 32))) := rfl
  obtain ⟨_, _, _, _, body, _, sweep, final⟩ := Files.dispatch_return which ran
  rw [final]
  apply (Files.driver_tasks sweep).trans
  refine Installs.retry_fields (P := fun g => g.tasks = k.tasks) (Q := fun g => g.tasks = k.tasks)
    (fun g a b c d e h => (Quiet.grow g a b c d e).tasks.trans h) ?_ rfl body
  intro ctx last v prior one
  rcases Installs.pipe_run _ _ one with same | ⟨_, _, _, _, _, _, _, same, _, placed⟩
  · exact same.tasks.trans prior
  · rw [placed]; exact same.tasks.trans prior

private theorem socketDispatchTasks {k raw answers cpu r}
    (ran : Syscalls.execute k 41 raw answers cpu = .ok r) : r.kernel.tasks = k.tasks := by
  have which : catalog.lookup 41 = some (Handler.returning fun raw =>
    Socket.Create.execute (.decode raw)) := rfl
  obtain ⟨_, _, _, _, body, _, sweep, final⟩ := Files.dispatch_return which ran
  rw [final]
  apply (Files.driver_tasks sweep).trans
  rcases Installs.socket_run _ body with same | ⟨_, _, _, _, _, same, _, placed⟩
  · exact same.tasks
  · rw [placed]; exact same.tasks

private theorem clockWaits {k raw answers cpu r}
    (ran : Syscalls.execute k 228 raw answers cpu = .ok r) : Coverage.WaitsKept k r.kernel := by
  have which : catalog.lookup 228 = some (Handler.returning fun raw =>
    growingStacks (Time.ClockGettime.execute (.decode raw))) := rfl
  obtain ⟨_, _, _, _, body, _, sweep, final⟩ := Files.dispatch_return which ran
  rw [final]
  apply Coverage.WaitsKept.trans _ (.same (Files.driver_tasks sweep))
  refine Installs.retry_fields (P := Coverage.WaitsKept k) (Q := Coverage.WaitsKept k)
    (fun g a b c d e h => h.trans (.same (Quiet.grow g a b c d e).tasks)) ?_ (.refl _) body
  apply Procs.clock_body_preserves
  · intro g u h frame
    cases frame
    exact h.trans (.same rfl)
  · intro g pid f h _ _
    exact h.trans (.same rfl)
  · intro v ctx last value h ran
    obtain ⟨_, _, _, found, kernel⟩ := Contracts.Attempt.modifyCurrentTask_run ran
    rw [kernel]
    exact h.trans (.setTask found (fun _ _ blocked => blocked))

private theorem sleepWaits {k : KernelData} {raw answers cpu r tid} (parent : k.current = some pid1)
    (child : tid ≠ pid1)
    (ran : Syscalls.execute k 230 raw answers cpu = .ok r) : r.kernel.task? tid = k.task? tid := by
  let S := fun g : KernelData => g.current = some pid1 ∧ g.task? tid = k.task? tid
  have same {g u : KernelData} (old : S g) (tasks : u.tasks = g.tasks) (current : u.current = g.current) :
      S u := ⟨current.trans old.1, (congrArg (fun rows => rows.get? tid) tasks).trans old.2⟩
  have change {g : KernelData} {q : Tid} (old : S g) (sel : g.current = some q) (t : Task) :
      S (g.setTask q t) := by
    obtain rfl : q = pid1 := Option.some.inj (sel.symm.trans old.1)
    exact ⟨old.1, by simpa only [task?_setTask, ite_eq_right child.symm] using old.2⟩
  have handler : Execs.Outcomes S (fun _ => S) (Time.Nanosleep.execute (.decode raw)) := by
    refine Procs.sleep_outcomes (S := S) (T := fun _ => S) _ (fun _ _ old => old) ?_ ?_ ?_
    · intro ctx last v old run
      obtain ⟨_, _, sel, _, kernel⟩ := Contracts.Attempt.modifyCurrentTask_run run
      exact kernel ▸ change old sel _
    · intro clock ctx last v old run
      obtain ⟨time, kernel⟩ := Contracts.Sink.read_time_kernel run
      exact kernel ▸ same old rfl rfl
    · intro timer ctx last v old run
      obtain ⟨_, _, _, _, sel, _, _, kernel⟩ := Contracts.Attempt.block_run_frame run
      exact kernel ▸ change old sel _
  have which : catalog.lookup 230 = some (fun raw => growingStacks (Time.Nanosleep.execute (.decode raw))) := rfl
  have initial : S k := ⟨parent, rfl⟩
  exact (Walk.dispatch_rel (R := S) (post := fun _ => True) which (fun body => ⟨Installs.retry_fields
    (P := S) (Q := S) (fun g a b c d e old =>
      same old (Quiet.grow g a b c d e).tasks (Quiet.grow g a b c d e).current)
    handler initial body, trivial⟩) (fun old quiet => same old quiet.tasks quiet.current) ran).1.2

private theorem killWaits {k u : KernelData} {id group} (effect : Contracts.Sink.ChildKillEffect k group id u) :
    Coverage.WaitsKept k u := by
  have flag (g : KernelData) (q : Tid) : Coverage.WaitsKept g
      (g.modifyTask q fun t => {t with sharedSignalWake := true}) :=
    .modifyTask _ _ _ (fun _ _ _ blocked => blocked)
  have wake : Coverage.WaitsKept k (k.wakeForSignal group id Signal.SIGKILL).1 := by
    unfold KernelData.wakeForSignal
    dsimp only
    split <;> try exact .refl _
    split
    · exact flag _ _
    · split <;> try exact .refl _
      exact Coverage.WaitsKept.trans (.same rfl) (flag _ _)
  cases effect with
  | unchanged => exact .refl _
  | queued _ _ => exact wake
  | committed _ => exact wake

/-- A newly forked child is parked. Pause changes only PID 1. Signal wakeup
preserves task phases, and descriptor and entropy handlers preserve the task table. -/
theorem parentReplyWait {h s w u} {answers es c tid entry wait}
    (inv : Invariant installed h s w) (mi : MachineInv s) (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (parent : c.tid = pid1)
    (child : tid ≠ pid1) (number : c.nr ∈ [2,3,16,34,41,57,62,228,230,293,318])
    (held : Coverage.WaitingAt u.external tid entry wait) : Coverage.WaitingAt s.external tid entry wait := by
  obtain ⟨owner, num, rawArgs, result⟩ := c
  change owner = pid1 at parent
  subst owner
  obtain ⟨ref, pending, nr, args, _⟩ := Contracts.Attempt.call_reply rfl seen
  obtain ⟨r, ran, done_⟩ := Files.reply_dispatch_of_allow (tid := pid1)
    (fun ref _ => by simp [Engine.seccompVerdict, mi.seccomp pid1 ref.task (Option.get_mem ref.present)])
    step seen rfl
  rw [nr, args, BitVec.ofNat_toNat] at ran
  rw [nr] at number
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have finish (raw : Coverage.WaitsKept s.external r.kernel) (after : Files.DeliveryReady r.kernel)
      (ordinary : ∀ ctx fp, r.outcome ≠ .restores ctx fp) : Coverage.WaitingAt s.external tid entry wait :=
    raw tid entry wait ((ScheduleRows.complete after ordinary done_).waits tid entry wait held)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at number
  rcases number with n | n | n | n | n | n | n | n | n | n | n
  · have eq : Engine.syscallNumber ref.entry.context = 2 := BitVec.eq_of_toNat_eq n
    rw [eq] at ran
    have frame := Opens.kept ready ran
    exact finish (.same (Files.open_dispatch_process_tables ran).1) frame.1.2 frame.2.1
  · have eq : Engine.syscallNumber ref.entry.context = 3 := BitVec.eq_of_toNat_eq n
    rw [eq] at ran
    have frame := Handlers.close mi.sockets ran
    exact finish (.same (congrArg Prod.snd (ProcOpen.close_dispatch_frames mi.sockets ran).1))
      (frame.1.ready ready) frame.2.1
  · have eq : Engine.syscallNumber ref.entry.context = 16 := BitVec.eq_of_toNat_eq n
    have site := ChildCases.ioctlSite mi ref eq
    rw [eq] at ran
    have frame := Handlers.ioctl site ran
    apply finish _ (frame.1.ready ready) frame.2.1
    refine (Walk.dispatch_rel (R := Coverage.WaitsKept s.external) (post := fun out => ∃ v, out = .returns v)
      (handler := fun raw => growingStacks (Ioctl.execute (.decode raw))) rfl ?_
      (fun old quiet => old.trans (.same quiet.tasks)) ran).1
    intro last out body
    exact Procs.ioctl_body_preserves _ (fun g a b c d e h => h.trans (.same (Quiet.grow g a b c d e).tasks))
      (fun h frame => by cases frame; exact h.trans (.same rfl)) (fun _ h => h.trans (.same rfl)) (.refl _) site body
  · have eq : Engine.syscallNumber ref.entry.context = 34 := BitVec.eq_of_toNat_eq n

    have paused := Cleanup.pid1_pause_reply_frame mi.pid1.pid1Quiet pending eq (mi.pid1.pid1Process.seccomp ref) answers
    cases answers with
    | cons a rest => rw [paused] at step; contradiction
    | nil =>
      obtain ⟨_, _, edge, _, _, _, _, _, _, frame⟩ := paused
      cases (Step.Result.next.inj (edge.symm.trans step)).1
      obtain ⟨t, row, ph⟩ := held
      exact ⟨t, (frame.peer tid child).symm.trans row, ph⟩
  · have eq : Engine.syscallNumber ref.entry.context = 41 := BitVec.eq_of_toNat_eq n
    rw [eq] at ran
    have plain : NotFork s.external := by
      intro t e selected found phase
      obtain ⟨_, row, pendingPhase⟩ := pendingSyscall_lookup ref

      cases Option.some.inj (row.symm.trans found)
      cases Task.Phase.syscall.inj (pendingPhase.symm.trans phase)
      rw [eq]; decide
    have frame := Handlers.socket_kept plain ran
    exact finish (.same (socketDispatchTasks ran)) (frame.1.2 ready) frame.2.1
  · have eq : Engine.syscallNumber ref.entry.context = 57 := BitVec.eq_of_toNat_eq n
    obtain ⟨frame, v, out⟩ := ForkRows.pending mi ref eq ran
    exact finish (forkWaits frame) (frame.ready ready) (by rw [out]; exact fun _ _ => nofun)
  · have eq : Engine.syscallNumber ref.entry.context = 62 := BitVec.eq_of_toNat_eq n
    rw [eq] at ran
    have frame := Handlers.kill ready ran
    apply finish _ (frame.1.ready ready) frame.2.1
    refine (Walk.dispatch_rel (R := Coverage.WaitsKept s.external) (post := fun _ => True)
      (handler := Kill.execute) rfl (fun body => ?_) (fun old quiet => old.trans (.same quiet.tasks)) ran).1
    obtain ⟨_, _, changed⟩ := Procs.KillCall.handlerEffect inv ref eq body
    exact ⟨killWaits changed, trivial⟩
  · have eq : Engine.syscallNumber ref.entry.context = 228 := BitVec.eq_of_toNat_eq n
    rw [eq] at ran
    have frame := Handlers.clock_gettime ran
    exact finish (clockWaits ran) (frame.1.ready ready) frame.2.1
  · have eq : Engine.syscallNumber ref.entry.context = 230 := BitVec.eq_of_toNat_eq n
    rw [eq] at ran
    have frame := Handlers.clock_nanosleep ran
    obtain ⟨t, row, phase⟩ := (ScheduleRows.complete (frame.1.ready ready) frame.2.1 done_).waits tid entry wait held
    exact ⟨t, (sleepWaits ref.selected child ran).symm.trans row, phase⟩
  · have eq : Engine.syscallNumber ref.entry.context = 293 := BitVec.eq_of_toNat_eq n
    rw [eq] at ran
    have frame := Handlers.pipe2_kept ran
    exact finish (.same (pipeDispatchTasks ran)) (frame.1.2 ready) frame.2.1
  · have eq : Engine.syscallNumber ref.entry.context = 318 := BitVec.eq_of_toNat_eq n
    rw [eq] at ran
    have frame := Handlers.getrandom ran
    exact finish (.same (Files.getrandom_dispatch_processes ran).1) (frame.1.ready ready) frame.2.1

end ProvableZdr.Gate.Proof.CallPolicy
