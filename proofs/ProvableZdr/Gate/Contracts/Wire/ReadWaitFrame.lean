import ProvableZdr.Gate.Contracts.Wire.ReadWaitHistory
import ProvableZdr.Gate.Contracts.Wire.ReadWaitDecision
import ProvableZdr.Gate.Proof.Machine.Pid1Phase
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs

/-- The remaining passive kernel handlers for the blocked-read history. Both
kernels must record the original wait when a different task handles a call. -/
theorem read_wait_peer_frame_of_handlers
    (runOrSwitch : ∀ {h s w d u es task entry wait}, Invariant installed h s w → MachineInv s →
      ((∃ i, d = .run i) ∨ (∃ id, d = .schedule id)) → Engine.step P s d = .next u es →
      u.external.task? pid1 = some task → task.phase = .blocked entry wait →
      ∃ old, s.external.task? pid1 = some old ∧ old.phase = .blocked entry wait)
    (others : ∀ {h s w d u es task entry wait}, Invariant installed h s w → MachineInv s →
      siteAt h s = .readFrame →
      ((∃ a, d = .reply a ∧ s.external.current ≠ some pid1) ∨ (∃ id a, d = .resume id a ∧ id ≠ pid1)) →
      Engine.step P s d = .next u es → u.external.task? pid1 = some task → task.phase = .blocked entry wait →
      Engine.syscallNumber entry.context = 0 →
      ∃ old, s.external.task? pid1 = some old ∧ old.phase = .blocked entry wait) :
    ReadWaitPeerFrame := by
  intro h s w d u es t entry wait inv mi site step found phase zero missed
  cases d with
  | run i => exact runOrSwitch inv mi (.inl ⟨i,rfl⟩) step found phase
  | schedule tid => exact runOrSwitch inv mi (.inr ⟨tid,rfl⟩) step found phase
  | network id event =>
    have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
    change EngineProjection.withoutNetworkObjects u = EngineProjection.withoutNetworkObjects s at view
    have same := congrArg (fun k : KernelState => k.external.task? pid1) view
    exact ⟨t,same ▸ found,phase⟩
  | trigger file ans => exact (Pid1Phase.trigger inv mi step).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact (Pid1Phase.reapExternal inv mi step).elim
  | reply a =>
    by_cases current : s.external.current = some pid1
    · obtain ⟨c,call,parent,nr⟩ := blocked_read_parent_reply mi current (Pid1Phase.reply inv mi step)
        found phase zero
      exact (missed c call parent nr).elim
    · exact others inv mi site (.inl ⟨a,rfl,current⟩) step found phase zero
  | resume id a =>
    by_cases who : id = pid1
    · subst id
      obtain ⟨c,call,parent,nr⟩ := blocked_read_parent_resume (Pid1Phase.resume inv mi step) step
        found phase zero
      exact (missed c call parent nr).elim
    · exact others inv mi site (.inr ⟨id,a,rfl,who⟩) step found phase zero

end ProvableZdr.Gate.Contracts.Wire
