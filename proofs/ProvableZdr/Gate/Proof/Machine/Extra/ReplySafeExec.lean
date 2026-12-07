import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecErrno
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecInstall
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecDeath
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafePrlimit
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecReplyPath

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Sub.ExecIsolation.ExecReplyPathProof

open LinuxUserPrelude Procs.Retry.Write in
/-- `childReturn` (ReplySafePrlimit) for a caller whose RLIMIT_NPROC flag `execve` cleared before
returning (lean-x86: `LinuxLemmas.Execve.limitCleared`). The flag is the only changed field. -/
private theorem clearedReturn {h s tid r v} (src : SourceFacts h s) (ready : Files.DeliveryReady r.kernel)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (out : r.outcome = .returns v) (normal : Errno.restartCode? v = none)
    (cur : r.kernel.current = some tid) (atTask : r.kernel.task? tid = some (LinuxLemmas.Execve.limitCleared call.task))
    {old now : Process} (group : s.external.process? call.task.process = some old)
    (groupR : r.kernel.process? call.task.process = some now) (queue : now.sharedPending = old.sharedPending) :
    Quiet.SafeResult (Engine.completeSyscall P s tid r) := by
  obtain ⟨_,source,phase⟩ := pendingSyscall_lookup call
  obtain ⟨_,facts⟩ := src.machine.procs
  obtain ⟨next,pending,task,_⟩ := pendingSyscall?_of cur atTask phase
  simp only [Engine.completeSyscall, Rseq.guardTransition, Quiet.areasKept_of_source src.machine.childCalls.rseq,
    ite_true, out, normal, Option.isSome_none, Bool.false_eq_true, ite_false, pending]
  let ret := Engine.resumeSyscall {s with external := r.kernel} next (Engine.returnFromSyscall next.entry v)
  let resumed := {next.task with phase := .user}
  have row : ret.external.task? tid = some resumed := by simp [ret,resumed,Engine.resumeSyscall,task?_setTask]
  change Quiet.SafeResult (Engine.deliverSignals P ret tid r.events)
  apply childDelivery row (proc := now)
  · change r.kernel.process? next.task.process = some now
    rw [task]; exact groupR
  · change next.task.rseqNotify = false
    rw [task]
    change call.task.rseqNotify = false
    exact src.extra.prefixRest.noNotify _ _ source
  · change next.task.process ≠ ProcessId.namespaceInit
    rw [task]
    change call.task.process ≠ ProcessId.namespaceInit
    rw [facts.leaders _ _ source]
    exact fun eq => child (congrArg ProcessId.leaderTid eq)
  · simpa only [ret, Engine.resumeSyscall, task?_setTask, ite_eq_right child] using ready.init
  · exact ready.actions _ _ groupR
  · intro i queued
    apply src.extra.stop.signals tid call.task old source group
    simpa only [resumed,task,queue,LinuxLemmas.Execve.limitCleared] using queued

private theorem execReturns {h s tid answers r v} (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 59)
    (ran : execute s.external 59 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (out : r.outcome = .returns v) (ready : Files.DeliveryReady r.kernel) :
    Quiet.SafeResult (Engine.completeSyscall P s tid r) := by
  obtain ⟨cur,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨child,leader,only,init,initRow,holds,differs,apart⟩ := child_start src.machine call nr
  obtain ⟨_,facts⟩ := src.machine.procs
  obtain ⟨proc,group⟩ := Procs.row_process facts.tasks found
  have unregistered := src.machine.childCalls.rseq tid call.task found
  have clear := src.extra.prefixRest.noNotify tid call.task found
  obtain ⟨mid,body,sweep⟩ := dispatch_exact
    (show catalog.lookup 59 = some (fun raw => growingStacks (Execve.execute raw)) from rfl) ran
  rw [out] at body
  let normal := fun (o : Outcome) (k : KernelData) =>
    o = .returns v → Errno.restartCode? v = none ∧ VM.NoKvm k ∧ k.current = some tid ∧
      (k.task? tid = some call.task ∨ k.task? tid = some (LinuxLemmas.Execve.limitCleared call.task)) ∧
      k.process? call.task.process = some proc
  have good (c last : Context) (o : Outcome) (grown : KernelFrame.Grows s.external c.kernel)
      (stage : (Execve.execute (Engine.syscallArguments call.entry.context)).run c = .ok (o,last)) : normal o last.kernel := by
    intro result
    subst o
    have lookup (q : Tid) : c.kernel.task? q = s.external.task? q := by simp only [KernelData.task?,grown.quiet.tasks]
    have state := CopyGrowth.kernel_after_growth grown
    have sockets : OnlyVsockSockets c.kernel := by rw [state]; exact src.machine.sockets
    have selected := grown.quiet.current.trans cur
    have located := (lookup tid).trans found
    have post := (execute_returns (init := init) sockets selected located child leader
      (fun q t seen => only q t ((lookup q).symm.trans seen))
      (fun q t seen same => congrArg ProcessId.leaderTid ((facts.leaders _ _ ((lookup q).symm.trans seen)).symm.trans
        (same.trans (facts.leaders _ _ found))))
      ((lookup _).trans initRow) apart holds differs rfl stage).2 v rfl
    have value : Errno.restartCode? v = none := ExecErrno.executeValue _ stage
    -- lean-x86: a returning `execve` may first clear the caller's RLIMIT_NPROC flag.
    have fresh' : Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task) = LinuxLemmas.Execve.limitCleared call.task :=
      VM.scheduleRefresh_eq (by simp only [LinuxLemmas.Execve.limitCleared]; rw [unregistered,clear]; rfl)
    rw [fresh'] at post
    rcases post with same | cleared | cleared
    · rw [same]
      refine ⟨value,?_,selected,.inl located,?_⟩
      · rw [state]; exact ⟨src.machine.pid1.noKvm.files,src.machine.pid1.noKvm.vms⟩
      · rw [state]; exact group
    all_goals
      rw [cleared]
      refine ⟨value,?_,selected,.inr (by rw [task?_setTask, ite_eq_left rfl]),?_⟩
      · rw [state]; exact ⟨src.machine.pid1.noKvm.files,src.machine.pid1.noKvm.vms⟩
      · rw [state]; exact group
  obtain ⟨ordinary,clean,sel,row,grp⟩ := (KernelFrame.stack_retries (Q := normal) (fun {c l o} grow => good c l o grow) body) rfl
  have final := sweep clean
  rcases row with row | row
  · exact childReturn src ready call child out ordinary (final ▸ sel) (final ▸ row) group (final ▸ grp) rfl
  · exact clearedReturn src ready call child out ordinary (final ▸ sel) (final ▸ row) group (final ▸ grp) rfl

theorem execveCompleted : Completed 59 := by
  intro h s w tid answers r inv src call pending turn nr ran ready nonrestore needs
  obtain ⟨child,_⟩ := child_start src.machine call nr
  cases out : r.outcome with
  | returns v => exact execReturns src call nr ran out ready
  | executes ip sp => exact execInstalled src call child nr ran out ready
  | exits => exact (needs (execDeath src call child ran out)).elim
  | blocked => exact (not_blocked call src.machine nr (nr ▸ ran) out).elim
  | restores ctx fp => exact (nonrestore ctx fp out).elim

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
