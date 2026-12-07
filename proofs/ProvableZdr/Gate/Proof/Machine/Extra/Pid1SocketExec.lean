import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketExecImage

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Procs Walk Execs KernelFrame

set_option maxHeartbeats 3200000 in
private theorem execute {k : KernelData} {tid task raw entry child id tbl}
    (h : HandlerState child k) (net : OnlyVsockSockets k) (pin : Pinned id tbl k)
    (current : k.current = some tid) (found : k.task? tid = some task)
    (phase : task.phase = .syscall entry) (off : tid ≠ pid1) :
    Outcomes (fun g => g = k) (fun _ g => Pinned id tbl g) (Execve.execute raw) := by
  let cleared := k.setTask tid (LinuxLemmas.Execve.limitCleared task)
  let refreshed := k.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))
  have h1 : HandlerState child refreshed := h.setTask found _ (by
    obtain ⟨_,flag⟩ := row_rseq h.facts.tasks found
    change rowView (Rseq.scheduleRefresh task) = _
    unfold rowView Rseq.scheduleRefresh
    simp only [flag]; cases task.rseq <;> rfl) rfl rfl
  have pin1 : Pinned id tbl refreshed := pin.replace (u := refreshed) off
    (t := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))
    (pin.2.2 tid task off found) (fun n => task?_setTask k tid n _) rfl
  have pin1L : Pinned id tbl cleared := pin.replace (u := cleared) off (t := LinuxLemmas.Execve.limitCleared task)
    (pin.2.2 tid task off found) (fun n => task?_setTask k tid n _) rfl
  have ret0 : ∀ g, g = k → Pinned id tbl g := fun _ eq => eq ▸ pin
  have ret1 : ∀ g, g = refreshed → Pinned id tbl g := fun _ eq => eq ▸ pin1
  have retL (_ : task.credentials.processLimitFlag = .possible) : ∀ g, g = cleared → Pinned id tbl g :=
    fun _ eq => eq ▸ pin1L
  have current1 : ∀ g, g = refreshed → g.current = some tid := by rintro g rfl; exact current
  have leaf (work : PendingExec) : Outcomes (fun g => g = refreshed) (fun _ g => Pinned id tbl g)
      (Execve.complete work) := by
    intro ctx last out same run
    have row : refreshed.task? tid = some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by simp only [refreshed,task?_setTask,ite_true]
    exact Pinned.complete (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (same ▸ h1)
      (by rw [same]; exact fun sid sock hit => net sid sock hit) (same ▸ pin1)
      (current1 _ same) (same ▸ row) phase off run
  have peersEmpty : ((k.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty = true := by
    rw [ExitGroupCall.members h.facts.leaders found]; simp
  intro ctx last out start ran
  exact Outcomes.execute (T := fun _ g => Pinned id tbl g) (raw := raw) current found peersEmpty
    (fun _ => ret0) (fun p _ => retL p) (fun _ => ret1) leaf start ran


theorem exec {s : KernelState} {tid r answers} (prior : Holds s.external) (mi : MachineInv s)
    (c : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber c.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber c.entry.context)
      (Engine.syscallArguments c.entry.context) answers (Engine.cpuInfo P) = .ok r) : Holds r.kernel := by
  have files := (KernelFrame.childExecveFilesFilters mi c nr ran).1.2.2.1
  obtain ⟨child,facts⟩ := mi.procs
  obtain ⟨cur,found,ph⟩ := pendingSyscall_lookup c
  have off : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending found ph
    have allowed := regs.1.allowed
    rw [nr] at allowed
    exact absurd allowed (by decide)
  rw [nr] at ran
  apply of_pinned prior mi (socketBack_of_files files)
  intro id table old
  refine (Walk.dispatch_rel (R := Pinned id table) (post := fun _ => True)
    (handler := fun raw => growingStacks (Execve.execute raw)) rfl ?_
    (fun prior q => prior.same q.tasks (by simp only [KernelData.fileTable?,q.tables])) ran).1
  intro last out ran
  refine ⟨?_,trivial⟩
  apply stack_retries (Q := fun _ k => Pinned id table k) _ ran
  intro c' l out growth one
  have a := growth.induct_state (ExitGroupCall.Active.of_machine mi facts) (fun _ _ _ _ _ _ h => h.grow ..)
  have q := growth.quiet
  exact execute a.handler a.sockets (old.same (u := c'.kernel) q.tasks (by simp only [KernelData.fileTable?,q.tables]))
    (q.current.trans cur) (by simpa only [KernelData.task?,q.tasks] using found) ph off rfl one

end ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles
