import ProvableZdr.Gate.Contracts.Wire.ReleaseWake

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser

/-- No early wake changes the waiting phase. On and after the deadline, the
next phase carries the exact reserved frame and its exhaustion decision. -/
theorem wake_phase {s : Session} {k i due f} (waiting : s.phase = .waitingToReply k i due f) (now : Nat) :
    (step s (.wake now)).phase = if now < due then .waitingToReply k i due f
      else .sending f (if i+1 == 2^64 then .paused else .ready k (i+1)) := by
  obtain ⟨life,ph,bytes,actions⟩ := s
  cases waiting
  by_cases early : now < due <;> simp! only [step,early,ite_true,ite_false] <;> rfl

end ProvableZdr.Gate.Contracts.Reply
