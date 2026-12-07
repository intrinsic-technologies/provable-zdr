import ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.Quiet
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.QuietResume

namespace ProvableZdr.Gate.Proof.Cleanup.C1
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- PID 1 cannot resume an open because the saved wait excludes that syscall number. -/
theorem openReply : OpenReply := by
  intro h s w d u es c inv _ _ _ _ _ issued nr
  rcases issued.packet with ⟨a, eq, _⟩ | ⟨_, _, _, _, _, found, ph, _, _, _, num, _⟩
  · exact ⟨a, eq⟩
  · exact (inv.sourceFacts.extra.stop.pid1_open_not_blocked found ph (num.symm.trans nr)).elim

theorem kill_reply {h s w d u es c} (inv : Invariant installed h s w)
    (issued : IssuedCall h ⟨s,d,u,es⟩ c) (nr : c.nr = 62) : ∃ a, d = .reply a := by
  rcases issued.packet with ⟨a, eq, _⟩ | ⟨_, _, entry, _, _, found, ph, _, _, _, num, _⟩
  · exact ⟨a, eq⟩
  · have impossible := inv.sourceFacts.extra.stop.pid1_blocked_number found ph
    have killed : Engine.syscallNumber entry.context = 62 := BitVec.eq_of_toNat_eq (num.symm.trans nr)
    simp [killed] at impossible

theorem killResult : KillResult := by
  intro h s w d u es c inv _ _ _ step _ issued nr
  obtain ⟨_, rfl⟩ := kill_reply inv issued nr
  exact Sub.HandlerWalks.kill_reply_completed inv step issued.observed issued.parent nr

/-- A completed kill has an observable return value. A saved syscall or blocked
entry at the successor would leave that value absent. -/
theorem killReturned {h s w d u es c} (inv : Invariant installed h s w)
    (step : Engine.step P s d = .next u es) (issued : IssuedCall h ⟨s,d,u,es⟩ c) :
    Sub.EmitCuts.CleanupReturn.KillReturned ⟨s,d,u,es⟩ c := by
  intro nr t entry found phase
  obtain ⟨a, rfl⟩ := kill_reply inv issued nr
  obtain ⟨n, result⟩ := Sub.HandlerWalks.kill_reply_completed inv step issued.observed issued.parent nr
  obtain ⟨_, _, _, _, value⟩ := Contracts.Attempt.call_reply (e := ⟨s, .reply a, u, es⟩) rfl issued.observed
  rw [issued.parent, result] at value
  rcases phase with ph | ⟨_, ph⟩ <;>
    simp [Contracts.Attempt.callValue, found, ph] at value

theorem childReturnSilence : ChildReturnSilence := by
  intro h s w d u es c inv mi _ _ step _ issued nr
  rcases List.mem_cons.mp nr with wait | kill
  · rcases issued.packet with ⟨a, rfl, _⟩ | ⟨_, _, entry, _, rfl, found, ph, _, _, _, num, _⟩
    · exact Sub.HandlerWalks.quiet_wait_reply a inv mi step issued.observed issued.parent wait (fun impossible => ((by decide : 61 ∉ ([0, 3] : List Nat)) impossible).elim)
    · obtain ⟨_, _, _, rfl⟩ := inv.sourceFacts.extra.stop.child_of_blocked_wait4 found ph
        (BitVec.eq_of_toNat_eq (num.symm.trans wait))
      obtain ⟨events, log⟩ := Sub.HandlerWalks.child_retry_quiet inv found ph step
      exact ⟨by simp [events], log⟩
  · have num : c.nr = 62 := List.mem_singleton.mp kill
    obtain ⟨a, rfl⟩ := kill_reply inv issued num
    exact Sub.HandlerWalks.quiet_kill_reply a inv mi step issued.observed issued.parent num (fun impossible => ((by decide : 62 ∉ ([0, 3] : List Nat)) impossible).elim)

end ProvableZdr.Gate.Proof.Cleanup.C1
