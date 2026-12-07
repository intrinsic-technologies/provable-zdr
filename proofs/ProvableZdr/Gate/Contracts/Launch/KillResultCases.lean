import ProvableZdr.Gate.Contracts.Launch.KillPresent
import ProvableZdr.Gate.Contracts.Launch.KillGone

namespace ProvableZdr.Gate.Proof
open LinuxUser Syscalls

/-- In the pinned handler every completed parent SIGKILL of a positive child
PID returns zero or ESRCH. Missing internal records cannot yield a third value. -/
theorem deadline_kill_outcome (raw : RawArguments) (ctx : Context) (sender : Task)
    (positive : 1 < (raw.arg1.setWidth 32).toInt)
    (bounded : (raw.arg1.setWidth 32).toInt < pidMaxLimit)
    (signal : (raw.arg2.setWidth 32).toNat = Signal.SIGKILL)
    (current : ctx.kernel.currentTask? = some sender) (cap : sender.credentials.capabilities.kill = true)
    (child : ∀ target, ctx.kernel.signalGroup? ⟨(raw.arg1.setWidth 32).toNat⟩ = some target →
      target ≠ sender.process ∧ target ≠ .namespaceInit)
    {out : Outcome} {last : Context} (ran : (Kill.execute raw).run ctx = .ok (out, last)) :
    out = .returns 0 ∨ out = .returns Errno.ESRCH.result := by
  cases found : ctx.kernel.signalGroup? ⟨(raw.arg1.setWidth 32).toNat⟩ with
  | none => exact .inr (kill_absent_outcome raw ctx sender positive bounded signal current cap found ran)
  | some target =>
    have pos : 0 < (raw.arg1.setWidth 32).toInt := by omega
    have notMin : raw.arg1.setWidth 32 ≠ BitVec.intMin 32 := by
      intro eq; rw [eq] at pos; revert pos; decide +kernel
    have valid : ¬ Signal.SIGKILL > Signal.NSIG := by decide
    have scan := ran
    simp only [Kill.execute, beq_eq_false_iff_ne.mpr notMin, Int.not_le.mpr bounded, decide_false,
      Bool.or_self, Bool.false_eq_true, ite_false, Int.not_le.mpr pos, signal, getCurrentTask,
      bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
      StateT.run, Except.bind, Except.pure, current, found, valid] at scan
    cases proc : ctx.kernel.process? target with
    | none => rw [proc] at scan; contradiction
    | some group =>
      cases leader : (((ctx.kernel.task? ⟨(raw.arg1.setWidth 32).toNat⟩).map fun t =>
        (⟨t.credentials, t.blockedSignals⟩ : ExitedLeader)) <|> group.exitedLeader) with
      | none =>
        simp only [proc, valid, ite_false, leader] at scan
        contradiction
      | some receiver =>
        obtain ⟨other, nonInit⟩ := child target found
        exact .inl (kill_present_outcome raw ctx sender target group receiver _ rfl pos bounded
          signal current cap found proc leader other nonInit ran)

end ProvableZdr.Gate.Proof
