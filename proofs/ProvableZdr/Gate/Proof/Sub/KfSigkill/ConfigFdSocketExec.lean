import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdSocketExecImage
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdPeerDispatch

/-! Socket-row projection of the execve dispatch walk in `Machine.Extra.Pid1SocketExec`. -/
namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.SocketExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Procs Walk Execs KernelFrame

set_option maxHeartbeats 3200000 in
private theorem execute {k : KernelData} {tid task raw entry child}
    (h : HandlerState child k) (net : OnlyVsockSockets k)
    (current : k.current = some tid) (found : k.task? tid = some task)
    (phase : task.phase = .syscall entry) (off : tid ≠ pid1) :
    Outcomes (fun g => g = k) (fun _ g => Files.SocketSurvivors k g) (Execve.execute raw) := by
  let cleared := k.setTask tid (LinuxLemmas.Execve.limitCleared task)
  let refreshed := k.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))
  have h1 : HandlerState child refreshed := h.setTask found _ (by
    obtain ⟨_,flag⟩ := row_rseq h.facts.tasks found
    change rowView (Rseq.scheduleRefresh task) = _
    unfold rowView Rseq.scheduleRefresh
    simp only [flag]; cases task.rseq <;> rfl) rfl rfl

  have h1L : HandlerState child cleared := h.setTask found _ rfl rfl rfl
  have ret0 : ∀ g, g = k → Files.SocketSurvivors k g := fun _ eq => eq ▸ .refl k
  have ret1 : ∀ g, g = refreshed → Files.SocketSurvivors k g := by rintro _ rfl; exact .refl k
  have retL : ∀ g, g = cleared → Files.SocketSurvivors k g := by rintro _ rfl; exact .refl k
  have task0 : ∀ g, g = k → g.currentTask? = some task := by
    rintro g rfl; simp [KernelData.currentTask?,current,found]
  have current1 : ∀ g, g = refreshed → g.current = some tid := by rintro g rfl; exact current
  have leaf (work : PendingExec) : Outcomes (fun g => g = refreshed) (fun _ g => Files.SocketSurvivors k g)
      (Execve.complete work) := by
    intro ctx last out same run
    have row : refreshed.task? tid = some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by simp only [refreshed,task?_setTask,ite_true]
    have rows := complete (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (same ▸ h1)
      (by rw [same]; exact fun sid sock hit => net sid sock hit)
      (current1 _ same) (same ▸ row) phase off run
    intro id sock present
    have pre := rows id sock present
    rw [same] at pre
    exact pre
  have peersEmpty : ((k.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty = true := by
    rw [ExitGroupCall.members h.facts.leaders found]; simp
  intro ctx last out start ran
  exact Outcomes.execute (T := fun _ g => Files.SocketSurvivors k g) (raw := raw) current found peersEmpty
    (fun _ => ret0) (fun _ _ => retL) (fun _ => ret1) leaf start ran

/-- Execve refusals, loader death and successful replacement each preserve the peer of
every socket that remains after the old task's resources have been released. -/
theorem dispatch {s : KernelState} {tid r answers} (mi : MachineInv s)
    (c : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber c.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber c.entry.context)
      (Engine.syscallArguments c.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ConnectedSurvivors s.external r.kernel := by
  obtain ⟨child,facts⟩ := mi.procs
  obtain ⟨cur,found,ph⟩ := pendingSyscall_lookup c
  have off : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending found ph
    have allowed := regs.1.allowed
    rw [nr] at allowed
    exact absurd allowed (by decide)
  rw [nr] at ran

  apply dispatch_connected (op := fun raw => growingStacks (Execve.execute raw)) rfl _ ran
  intro last out ran
  apply stack_retries (Q := fun _ k => ConnectedSurvivors s.external k) _ ran
  intro c' l out growth one
  have active := growth.induct_state (ExitGroupCall.Active.of_machine mi facts) (fun _ _ _ _ _ _ h => h.grow ..)
  have same : c'.kernel.sockets = s.external.sockets := by
    apply growth.induct_state (A := fun g => g.sockets = s.external.sockets) rfl
    intro k id lo n p _ old
    unfold StackGrowth.grow; split <;> exact old
  have q := growth.quiet
  have rows := execute active.handler active.sockets (q.current.trans cur)
    (by simpa only [KernelData.task?,q.tasks] using found) ph off rfl one
  apply connected_of_survivors
  intro id sock after
  simpa only [KernelData.socket?, same] using rows id sock after

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.SocketExec
