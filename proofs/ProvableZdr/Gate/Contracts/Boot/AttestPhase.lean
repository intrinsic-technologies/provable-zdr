import ProvableZdr.Gate.Contracts.Attempt.Observe
import ProvableZdr.Gate.Contracts.Wire.KillHistory

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser

/-- Before the first attestation request the monitor has neither an
active inference attempt nor a prior terminal kill. -/
theorem attest_phase {m : Model} {h : List Edge} (phase : (monAt m h).session.phase = .attest) :
    (monAt m h).active = none ∧ (monAt m h).terminalKill = false := by
  constructor
  · cases active : (monAt m h).active with
    | none => rfl
    | some j =>
      obtain ⟨q,_,ok⟩ := (Contracts.Attempt.monitor_inv m (history h)).active j active
      change Contracts.Attempt.PhaseOk (monAt m h).session.phase q at ok
      rw [phase] at ok
      exact ok.elim
  · let terminal (a : Monitor) := a.terminalKill = true → Contracts.Wire.TerminalPhase a.session.phase
    have fold (edges : List Edge) (a : Monitor) (old : terminal a) :
        terminal (edges.foldl (fun b e => {(observe m b e) with pos := b.pos + 1}) a) := by
      induction edges generalizing a with
      | nil => exact old
      | cons e edges ih =>
        apply ih
        exact (privconst% ProvableZdr.Gate.Contracts.Wire.KillHistory ProvableZdr.Gate.Contracts.Wire.keep_observe) m a e old
    have held : terminal (monAt m h) := fold h {} (by intro killed; contradiction)
    cases killed : (monAt m h).terminalKill with
    | false => rfl
    | true =>
      have last := held killed
      rw [phase] at last
      rcases last with impossible | impossible | impossible <;> contradiction

end ProvableZdr.Gate.Proof.Boot
