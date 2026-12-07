import ProvableZdr.Gate.Contracts.Launch.KillResult

namespace ProvableZdr.Gate.Proof
open LinuxUser Syscalls

/-- Every completed SIGKILL of a distinct, present child with known receiver credentials returns zero. -/
theorem kill_present_outcome (raw : RawArguments) (ctx : Context) (sender : Task)
    (target : ProcessId) (group : Process) (receiver : ExitedLeader)
    (pid : BitVec 32) (pidEq : pid = raw.arg1.setWidth 32)
    (positive : 0 < pid.toInt) (bounded : pid.toInt < pidMaxLimit)
    (signal : (raw.arg2.setWidth 32).toNat = Signal.SIGKILL)
    (current : ctx.kernel.currentTask? = some sender) (cap : sender.credentials.capabilities.kill = true)
    (found : ctx.kernel.signalGroup? ⟨pid.toNat⟩ = some target) (proc : ctx.kernel.process? target = some group)
    (leader : (((ctx.kernel.task? ⟨pid.toNat⟩).map fun t =>
      (⟨t.credentials, t.blockedSignals⟩ : ExitedLeader)) <|> group.exitedLeader) = some receiver)
    (other : target ≠ sender.process) (child : target ≠ .namespaceInit)
    {out : Outcome} {last : Context} (ran : (Kill.execute raw).run ctx = .ok (out, last)) :
    out = .returns 0 := by
  subst pid
  have notMin : raw.arg1.setWidth 32 ≠ BitVec.intMin 32 := by
    intro eq
    rw [eq] at positive
    revert positive
    decide +kernel
  have perm := kill_present_permission sender.credentials receiver.credentials cap
  have below : ¬ (raw.arg1.setWidth 32).toInt ≥ pidMaxLimit := Int.not_le.mpr bounded
  have nonzero : ¬ (raw.arg1.setWidth 32).toInt ≤ 0 := Int.not_le.mpr positive
  have valid : ¬ Signal.SIGKILL > Signal.NSIG := by decide
  have notInit : ctx.kernel.unkillable target = false := by simp [KernelData.unkillable, child]
  have disposition : Signal.defaultAction Signal.SIGKILL = .terminate false := by decide
  simp only [Kill.execute, beq_eq_false_iff_ne.mpr notMin, below, decide_false, Bool.or_self,
    Bool.false_eq_true, ite_false, nonzero, signal] at ran
  simp only [getCurrentTask, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, StateT.run, Except.bind, Except.pure, current, found, proc, valid,
    ite_false, leader, perm, Bool.not_true, Bool.and_false, Bool.false_eq_true] at ran
  simp [SendSignal.action, SendSignal.ignored, SendSignal.discardInitStop, SendSignal.queueEntry,
    notInit, child, other, Ne.symm other, disposition, Signal.SIGKILL, Signal.SIGSTOP, Signal.SIGCONT,
    Signal.unblockable, Signal.SIG_DFL, setKernel, modifyKernel, get, getThe, MonadStateOf.get,
    modify, modifyGet, MonadStateOf.modifyGet, pure, bind, StateT.bind, StateT.pure,
    Except.bind, Except.pure] at ran
  repeat' first
    | (cases ran; rfl)
    | contradiction
    | (split at ran <;> try simp only [StateT.bind, StateT.pure, StateT.get, StateT.modifyGet,
        StateT.run, bind, pure, Except.bind, Except.pure, Bool.false_eq_true, ite_false, ite_true] at ran)

end ProvableZdr.Gate.Proof
