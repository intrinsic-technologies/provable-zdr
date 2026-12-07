import LinuxUserProofs.VM.Timer
import ProvableZdr.Spec.Gate.Trace

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs

def TaskDecision : Decision → Bool
  | .run .. | .reply .. | .resume .. | .schedule .. => true
  | _ => false

/-- Reaping an unowned zombie changes process bookkeeping alone. -/
theorem reap_sockets {s u pid es} (step : Engine.step P s (.reapExternal pid) = .next u es) :
    u.external.sockets = s.external.sockets := by
  simp only [Engine.step] at step
  split at step
  · contradiction
  · split at step
    · rename_i next got
      cases step
      unfold KernelData.reapExternal at got
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
      obtain ⟨_, _, _, _, rfl⟩ := got
      rfl
    · contradiction

/-- A timerfd expiry changes timer state and its observers. -/
theorem trigger_sockets {s u fd answers es} (step : Engine.step P s (.trigger fd answers) = .next u es) :
    u.external.sockets = s.external.sockets := by
  rcases VM.engine_trigger_every P s fd answers with reject | ⟨_, _, _, _, _, _, _, expired, _⟩
  · rw [reject] at step; contradiction
  · rw [expired] at step; cases step; rfl

end ProvableZdr.Gate.Proof
