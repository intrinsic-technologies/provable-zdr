import ProvableZdr.Gate.Contracts.CallSetup.Census
import ProvableZdr.Gate.CryptoBridge.Interleaving

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser

/-- The wrapper starts with PID 1 selected in user mode, with no peer task
or reapable zombie. The actual CALL only pushes its return word. -/
theorem Refined.soloAtCryptoCall_of_endpoint {h w im e ret}
    (source : Endpoint installed h e.before w) (call : CryptoCall im e ret) :
    CryptoBridge.Solo pid1 e.after := by
  obtain ⟨current, user⟩ := CallSetup.active call
  have domain := source.refined.lifetime.atCall current user call.call
  have userTask : ∃ t, e.before.external.task? pid1 = some t ∧ t.phase = .user := by
    obtain ⟨t, found, phase⟩ := (Option.any_eq_true _ _).mp user
    exact ⟨t, found, by cases ht : t.phase <;> simp_all [Task.Phase.isUser]⟩
  have solo : CryptoBridge.Solo pid1 e.before :=
    ⟨current, userTask, domain.onlyTask, domain.noExternalZombie source.pid1Process⟩
  exact solo.of_tables (CallSetup.call_push source.refined.machine call).tables

theorem Refined.soloAtCryptoCall {h w im e ret}
    (source : Invariant installed h e.before w) (call : CryptoCall im e ret) :
    CryptoBridge.Solo pid1 e.after :=
  soloAtCryptoCall_of_endpoint source.endpoint call

end ProvableZdr.Gate.Proof
