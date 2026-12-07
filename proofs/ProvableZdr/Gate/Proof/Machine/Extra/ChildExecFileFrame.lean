import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecComplete
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Exec

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Procs Walk Execs

private def OnExec (start : OpenFileTable) (out : Outcome) (k : KernelData) : Prop :=
  ∀ ip sp, out = .executes ip sp → FileOffsets start k.openFiles

set_option maxHeartbeats 3200000 in
/-- The single-threaded exec path refreshes the caller before reaching
the loader, and every other successful return is an errno. The read-only
prefix uses the same case split as `Procs.ExecCall.execute`. -/
private theorem execute_offsets {k : KernelData} {tid task raw entry child}
    (h : HandlerState child k) (net : OnlyVsockSockets k) (current : k.current = some tid)
    (found : k.task? tid = some task) (phase : task.phase = .syscall entry) (off : tid ≠ pid1) :
    Outcomes (fun g => g = k) (OnExec k.openFiles) (Execve.execute raw) := by
  let cleared := k.setTask tid (LinuxLemmas.Execve.limitCleared task)
  let refreshed := k.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))
  have h1 : HandlerState child refreshed := h.setTask found _ (by
    obtain ⟨_,flag⟩ := row_rseq h.facts.tasks found
    change rowView (Rseq.scheduleRefresh task) = _
    unfold rowView Rseq.scheduleRefresh
    simp only [flag]; cases task.rseq <;> rfl) rfl rfl
  have h1L : HandlerState child cleared := h.setTask found _ rfl rfl rfl
  have ret0 (v) : ∀ g, g = k → OnExec k.openFiles (.returns v) g := fun _ _ _ _ => nofun
  have ret1 (v) : ∀ g, g = refreshed → OnExec k.openFiles (.returns v) g := fun _ _ _ _ => nofun
  have retL (_ : task.credentials.processLimitFlag = .possible) (v) : ∀ g, g = cleared → OnExec k.openFiles (.returns v) g := fun _ _ _ _ => nofun
  have task0 : ∀ g, g = k → g.currentTask? = some task := by
    rintro _ rfl; simp [KernelData.currentTask?,current,found]
  have current1 : ∀ g, g = refreshed → g.current = some tid := by rintro _ rfl; exact current
  have leaf (work : PendingExec) : Outcomes (fun g => g = refreshed) (OnExec k.openFiles) (Execve.complete work) := by
    rintro ctx last out same run ip sp rfl
    have row : refreshed.task? tid = some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by simp [refreshed,task?_setTask]
    have files : ctx.kernel.openFiles = refreshed.openFiles := congrArg KernelData.openFiles same
    exact files ▸ commit_offsets (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (same ▸ h1) (same ▸ show OnlyVsockSockets refreshed from fun id sock got => net id sock got)
        (current1 _ same) (same ▸ row) phase off run
  have peersEmpty : ((k.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty = true := by
    rw [ExitGroupCall.members h.facts.leaders found]; simp
  intro ctx last out start ran
  exact Outcomes.execute (T := OnExec k.openFiles) (raw := raw) current found
    peersEmpty ret0 retL ret1 leaf start ran

/-- Real syscall dispatch can retry stack growth before execve commits.
Each retry leaves the descriptions in place, and driver release on return
can only run on a scalar return. -/
theorem handler_offsets {s : KernelState} {tid r answers} (mi : MachineInv s)
    (c : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber c.entry.context = 59)
    (run : Syscalls.execute s.external (Engine.syscallNumber c.entry.context) (Engine.syscallArguments c.entry.context)
      answers (Engine.cpuInfo P) = .ok r) {ip sp} (out : r.outcome = .executes ip sp) :
    FileOffsets s.external.openFiles r.kernel.openFiles := by
  obtain ⟨child,facts⟩ := mi.procs
  obtain ⟨cur,found,phase⟩ := pendingSyscall_lookup c
  have off : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending found phase
    have allowed := regs.1.allowed
    rw [nr] at allowed
    exact absurd allowed (by decide)
  rw [nr] at run
  unfold Syscalls.execute at run
  have which : catalog.lookup 59 = some (fun raw => growingStacks (Execve.execute raw)) := rfl
  rw [which] at run
  obtain ⟨last,wrapped,eq⟩ := runOutcome_ok run
  rw [eq]
  suffices effect : Procs.ExecCall.Result child r.outcome last.kernel ∧ OnExec s.external.openFiles r.outcome last.kernel from
    effect.2 ip sp out
  apply (privconst% ProvableZdr.Gate.Proof.Machine.ProcessExec ProvableZdr.Gate.Proof.Procs.ExecCall.driver) _ wrapped
  intro o mid body
  apply retry_exit (P := fun k => HandlerState child k ∧ OnlyVsockSockets k ∧ k.current = some tid ∧
      k.task? tid = some c.task ∧ k.openFiles = s.external.openFiles)
    (Q := fun o k => Procs.ExecCall.Result child o k ∧ OnExec s.external.openFiles o k) _ _ _ body
  · intro k id addr n perm kind h
    refine ⟨h.1.grow ..,?_⟩
    unfold StackGrowth.grow
    split <;> exact h.2
  · intro ctx last o h accepted
    obtain ⟨result,_⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.ProcessExec ProvableZdr.Gate.Proof.Procs.ExecCall.execute)
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 phase off rfl accepted
    refine ⟨result,?_⟩
    rw [←h.2.2.2.2]
    exact execute_offsets h.1 h.2.1 h.2.2.1 h.2.2.2.1 phase off rfl accepted
  · exact ⟨.of_machine mi facts,mi.sockets,cur,found,rfl⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
