import ProvableZdr.Gate.Contracts.Launch.KillResult

namespace ProvableZdr.Gate.Proof
open LinuxUser Syscalls

/-- For a positive child PID absent from the modeled signal groups, any
completed SIGKILL by a sender with CAP_KILL returns ESRCH. -/
theorem kill_absent_outcome (raw : RawArguments) (ctx : Context) (sender : Task)
    (positive : 1 < (raw.arg1.setWidth 32).toInt)
    (bounded : (raw.arg1.setWidth 32).toInt < pidMaxLimit)
    (signal : (raw.arg2.setWidth 32).toNat = Signal.SIGKILL)
    (current : ctx.kernel.currentTask? = some sender) (cap : sender.credentials.capabilities.kill = true)
    (absent : ctx.kernel.signalGroup? ⟨(raw.arg1.setWidth 32).toNat⟩ = none)
    {out : Outcome} {last : Context} (ran : (Kill.execute raw).run ctx = .ok (out, last)) :
    out = .returns Errno.ESRCH.result := by
  have notMin : raw.arg1.setWidth 32 ≠ BitVec.intMin 32 := by
    intro eq; rw [eq] at positive; revert positive; decide +kernel
  have notOne : raw.arg1.setWidth 32 ≠ 1 := by
    intro eq; rw [eq] at positive; revert positive; decide +kernel
  have nonzero : ¬ (raw.arg1.setWidth 32).toInt ≤ 0 := by omega
  simp only [Kill.execute, beq_eq_false_iff_ne.mpr notMin, Int.not_le.mpr bounded,
    decide_false, Bool.or_self, Bool.false_eq_true, ite_false, nonzero, signal] at ran
  simp only [getCurrentTask, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, StateT.run, Except.bind, Except.pure, current, absent, cap,
    show (Signal.SIGKILL == 0) = false by decide,
    show (Signal.SIGKILL != 0) = true by decide, bne_iff_ne.mpr notOne,
    decide_false, Bool.not_true,
    Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or, Bool.true_and,
    Bool.and_true, Bool.false_eq_true, ite_false] at ran
  cases known : ctx.kernel.externalPid (raw.arg1.setWidth 32).toNat with
  | true =>
    simp only [known, ite_true] at ran
    contradiction
  | false =>
    simp only [known, Bool.false_eq_true, ite_false, StateT.bind, StateT.get, StateT.run,
      Except.bind, pure, Except.pure, bind] at ran
    cases read : Kill.ExternalChoice.read? (raw.arg2.setWidth 32).toNat
        (ctx.kernel.externalPid (raw.arg1.setWidth 32).toNat) sender.credentials.capabilities.kill ctx with
    | error stop => simp only [read] at ran; contradiction
    | ok pair =>
      obtain ⟨choice,after⟩ := pair
      simp only [read] at ran
      cases choice with
      | none =>
        simp only [signal, show (Signal.SIGKILL == 0) = false by decide, Bool.false_eq_true,
          ite_false] at ran
        contradiction
      | some choice =>
        cases choice with
        | present null => rw [signal] at null; exact absurd null (by decide)
        | failed err allowed =>
          have esrch : err = Errno.ESRCH := by
            rcases allowed with ⟨same,_⟩ | ⟨above,_⟩ | ⟨_,_,denied⟩
            · exact same
            · rw [signal] at above; exact absurd above (by decide)
            · rw [cap] at denied; cases denied
          subst esrch
          cases ran
          rfl

end ProvableZdr.Gate.Proof
