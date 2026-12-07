import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Proof.ReceiveEndSilent
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs.EngineProjection

/-- An accepted decision of PID 1, or of no task, that completes no call emits nothing. -/
theorem parent_noCall_noEmission {h : List Edge} {s u : KernelState} {d : Decision}
    {es : List Event} (mi : MachineInv s) (net : NetworkDecision d = false)
    (parent : ∀ t, actor s d = some t → t = pid1) (step : Engine.step P s d = .next u es)
    (noCall : (Edge.mk s d u es).call = none) : NoEmission h s d u es := by
  have parentEdge : ∀ t, (Edge.mk s d u es).actor = some t → t = pid1 := parent
  cases d with
  | network id a => simp [NetworkDecision] at net
  | trigger file answers => exact (ReceiveEndSilent.trigger_impossible mi step).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨rfl, log⟩ := ReceiveEndSilent.reap_silent step
    exact ReceiveEndSilent.noEmission_of_silent rfl parentEdge log
  | run i =>
    have cur : s.external.current = some pid1 := by
      cases c : s.external.current with
      | none => simp [Engine.step, c] at step
      | some t => rw [parent t c]
    obtain ⟨rfl, log⟩ := ReceiveEndSilent.pid1_run_silent mi cur step
    exact ReceiveEndSilent.noEmission_of_silent rfl parentEdge log
  | schedule t =>
    obtain rfl := parent t rfl
    obtain ⟨rfl, log⟩ := ReceiveEndSilent.pid1_schedule_silent mi step
    exact ReceiveEndSilent.noEmission_of_silent rfl parentEdge log
  | reply answers =>
    obtain ⟨rfl, log⟩ := ReceiveEndSilent.pid1_reply_noCall_silent mi parent step noCall
    exact ReceiveEndSilent.noEmission_of_silent noCall parentEdge log
  | resume t answers =>
    exact (ReceiveEndSilent.resume_without_call step noCall).elim

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
