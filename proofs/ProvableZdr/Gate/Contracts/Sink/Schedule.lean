import ProvableZdr.Gate.Contracts.Sink.ScheduleRefresh
import ProvableZdr.Gate.Proof.AttemptDrain
import LinuxUserProofs.Process.ScheduleFrame
import LinuxUserProofs.Step.Effect
import ProvableZdr.Gate.Contracts.Cleanup.Quiet

namespace ProvableZdr.Gate.Contracts.Sink
open LinuxUser LinuxUserProofs ProvableZdr.Spec ProvableZdr.Spec.Gate ProvableZdr.Gate.Proof

private theorem user_return_tables {s u : KernelState} {tid : Tid} {es out}
    (step : Rseq.onUserReturn tid (.next s es) = .next u out) :
    pipeTables u.external = pipeTables s.external := by
  simp only [Rseq.onUserReturn] at step
  cases ran : Rseq.refreshIfNotified s.external tid with
  | error stop => rw [ran] at step; cases stop <;> contradiction
  | ok k => rw [ran] at step; cases step; exact refresh_if_notified_tables ran

theorem deliver_quiet_tables {p : Machine.Platform} {s u : KernelState} {tid : Tid} {t : Task} {es out interrupted growths}
    (found : s.external.task? tid = some t) (quiet : t.signalPending = false)
    (step : Engine.deliverSignals p s tid es interrupted growths = .next u out) :
    pipeTables u.external = pipeTables s.external := by
  simp only [Engine.deliverSignals, found, quiet, Bool.false_eq_true, ite_false] at step
  cases interrupted with
  | none => exact user_return_tables step
  | some saved =>
    obtain ⟨nr, code⟩ := saved
    have frame := user_return_tables (s := Engine.settleInterrupted s nr code none) step
    simpa only [Engine.settleInterrupted, Machine.ThreadContext.install, Option.bind_none] using frame

end ProvableZdr.Gate.Contracts.Sink
