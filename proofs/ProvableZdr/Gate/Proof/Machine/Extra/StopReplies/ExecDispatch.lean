import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.ExecComplete
import ProvableZdr.Gate.Proof.Machine.ProcessExec

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.StopReplies.Exec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk Procs Execs

set_option maxHeartbeats 3200000 in
private theorem execute {hist s k tid task raw entry child} (held : Held hist s k) (h : HandlerState child k)
    (net : OnlyVsockSockets k) (current : k.current = some tid) (found : k.task? tid = some task)
    (phase : task.phase = .syscall entry) (off : tid ≠ pid1) :
    Outcomes (fun g => g = k) (fun _ => Held hist s) (Execve.execute raw) := by
  let cleared := k.setTask tid (LinuxLemmas.Execve.limitCleared task)
  let refreshed := k.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))
  have h1 : HandlerState child refreshed := h.setTask found _ (by
    obtain ⟨_,flag⟩ := row_rseq h.facts.tasks found
    change rowView (Rseq.scheduleRefresh task) = _
    unfold rowView Rseq.scheduleRefresh
    simp only [flag]; cases task.rseq <;> rfl) rfl rfl
  have h1L : HandlerState child cleared := h.setTask found _ rfl rfl rfl
  have next : Held hist s refreshed := setCaller held found phase (.inl phase)
    (held.stop.exitWork _ _ found).1 rfl (fun _ x => x)
  have nextL : Held hist s cleared := setCaller held found phase (.inl phase)
    (held.stop.exitWork _ _ found).1 rfl (fun _ x => x)
  have ret0 : ∀ g, g = k → Held hist s g := fun _ eq => eq ▸ held
  have ret1 : ∀ g, g = refreshed → Held hist s g := fun _ eq => eq ▸ next
  have retL (_ : task.credentials.processLimitFlag = .possible) : ∀ g, g = cleared → Held hist s g :=
    fun _ eq => eq ▸ nextL
  have task0 : ∀ g, g = k → g.currentTask? = some task := by
    rintro g rfl; simp [KernelData.currentTask?, current, found]
  have current1 : ∀ g, g = refreshed → g.current = some tid := by rintro g rfl; exact current
  have leaf (work : PendingExec) : Outcomes (fun g => g = refreshed) (fun _ => Held hist s) (Execve.complete work) := by
    intro ctx last out same run
    have row : refreshed.task? tid = some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by
      simp only [refreshed, task?_setTask, ite_true]
    exact complete (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (same ▸ next) (same ▸ h1)
      (by rw [same]; exact fun id sock hit => net id sock hit) (current1 _ same) (same ▸ row) phase off run
  have peersEmpty : ((k.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty = true := by
    rw [ExitGroupCall.members h.facts.leaders found]; simp
  intro ctx last out start ran
  exact Outcomes.execute (T := fun _ => Held hist s) (raw := raw) current found peersEmpty
    (fun _ => ret0) (fun p _ => retL p) (fun _ => ret1) leaf start ran

/-- Stack-growth retries preserve the gate's stop facts up to the final exec
attempt. On an error return the empty KVM state makes the driver sweep inert. -/
theorem dispatch {hist s tid answers child r} (stop : KernelStop hist s) (noStart : NoStarting s.external)
    (mi : MachineInv s) (facts : Facts s.external child) (call : KernelData.PendingSyscall s.external tid)
    (off : tid ≠ pid1) (ran : Syscalls.execute s.external 59 (Engine.syscallArguments call.entry.context) answers
      (Engine.cpuInfo P) = .ok r) : ExecCall.Result child r.outcome r.kernel ∧ Held hist s r.kernel := by
  obtain ⟨cur,found,ph⟩ := pendingSyscall_lookup call
  unfold Syscalls.execute at ran
  rw [show catalog.lookup 59 = some (fun raw => growingStacks (Execve.execute raw)) from rfl] at ran
  obtain ⟨last,whole,kernel⟩ := runOutcome_ok ran
  rw [kernel]
  apply (privconst% ProvableZdr.Gate.Proof.Machine.ProcessExec ProvableZdr.Gate.Proof.Procs.ExecCall.driver)
    (Q := fun _ => Held hist s) _ whole
  intro out mid body
  apply KernelFrame.stack_retries (Q := fun o k => ExecCall.Result child o k ∧ Held hist s k) _ body
  intro c l v grows raw
  have h := grows.induct_state (A := HandlerState child) (.of_machine mi facts)
    (fun _ _ _ _ _ _ state => state.grow ..)
  have net : OnlyVsockSockets c.kernel := by rw [CopyGrowth.kernel_after_growth grows]; exact mi.sockets
  have q := grows.quiet
  have atTid : c.kernel.task? tid = some call.task := by simpa only [KernelData.task?,q.tasks] using found
  have actual := (privconst% ProvableZdr.Gate.Proof.Machine.ProcessExec ProvableZdr.Gate.Proof.Procs.ExecCall.execute)
    h net (q.current.trans cur) atTid ph off rfl raw
  exact ⟨actual.1,execute (growth stop noStart grows) h net (q.current.trans cur) atTid ph off rfl raw⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.StopReplies.Exec
