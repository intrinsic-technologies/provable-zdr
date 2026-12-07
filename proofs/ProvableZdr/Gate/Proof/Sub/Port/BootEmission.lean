import ProvableZdr.Gate.Proof.Sub.Port.BootEmission.Observation
import ProvableZdr.Gate.Proof.Sub.Port.BootEmission.Source
import ProvableZdr.Gate.Proof.Sub.Port.BootEmission.SocketReply
import ProvableZdr.Gate.Proof.Sub.Port.BootEmission.SocketResume
import ProvableZdr.Gate.Contracts.Launch.ParentSilent
import ProvableZdr.Gate.Proof.ReceiveEndSilent

/-! # Boot emission coverage from the boot ledger -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- Named premise: machine cuts and refinement after a boot socket transition
at the same cursor, as `DeadlineReturnState` for the deadlines site. -/
def BootReturnState : Prop :=
  ∀ {h s w d u es c}, Invariant installed h s w → MachineInv s → gateSite h s d = .boot →
    Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c → c.tid = pid1 →
    SocketAction h ⟨s, d, u, es⟩ c →
    MachineCuts installed (h ++ [⟨s, d, u, es⟩]) u w ∧ Refinement installed (h ++ [⟨s, d, u, es⟩]) u w

/-- The boot ledger supplies the decision and call classification. The boot return state supplies
the cuts and refinement for observed socket transitions. -/
theorem emissionCoverage_of_ledger
    (ledger : ∀ {h s w}, Invariant installed h s w → BootLedger h s)
    (state : BootReturnState) : EmissionCoverage := by
  intro h s w d u es inv mi _ _ net _ site step
  have boot := gateSite_parent_of_ne_launch site (by decide)
  have st := ledger inv boot
  have assemble {c} (seen : (Edge.mk s d u es).call = some c) (who : c.tid = pid1)
      (observed : BootCallObservation h ⟨s, d, u, es⟩ c) :
      NoEmission h s d u es ∨ EmissionStep h s w d u es := by
    rcases observed with silent | ⟨packet, log⟩
    · exact .inl silent
    · obtain ⟨cuts, refined⟩ := state inv mi site step seen who packet
      exact .inr ⟨⟨c, seen, who, packet⟩, log, st.phase, cuts, refined⟩
  cases Launch.parent_turn (by decide) mi net site step with
  | run i current => exact .inl (Launch.pid1_run_noEmission mi current step)
  | schedule => exact .inl (Launch.pid1_schedule_noEmission mi step)
  | reply answers current =>
    cases seen : (Edge.mk s (.reply answers) u es).call with
    | none =>
      have parent : ∀ tid, s.external.current = some tid → tid = pid1 :=
        fun tid eq => Option.some.inj (eq.symm.trans current)
      obtain ⟨empty, log⟩ := ReceiveEndSilent.pid1_reply_noCall_silent mi parent step seen
      subst es
      exact .inl (ReceiveEndSilent.noEmission_of_silent seen (fun tid act => parent tid act) log)
    | some c =>
      have who : c.tid = pid1 := Option.some.inj ((Files.actor_of_call seen).symm.trans current)
      have origin := Contracts.Attempt.call_reply rfl seen
      rw [who] at origin
      obtain ⟨call, pending, _, _, _⟩ := origin
      obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
      obtain ⟨k, marker | socket⟩ :=
        carried_call_source inv mi boot st step (fun _ eq => by cases eq) found (.inl phase)
      · exact .inl (marker_reply_noEmission k marker pending seen)
      · exact assemble seen who (socket_reply_observation k socket pending seen who)
  | resume answers =>
    obtain ⟨c, seen, who⟩ := Files.resumed_call step
    obtain ⟨task, entry, wait, found, phase, off⟩ := Files.resumed_blocked_task step
    obtain ⟨k, marker | socket⟩ :=
      carried_call_source inv mi boot st step (fun _ eq => by cases eq) found (.inr (.inl ⟨wait, phase⟩))
    · have row := (st.rows.2 task found).2.2.1 entry wait phase
      cases K2a.row_settled marker row
    · exact assemble seen who (socket_resume_observation k socket phase off seen who)

end ProvableZdr.Gate.Proof.Boot
