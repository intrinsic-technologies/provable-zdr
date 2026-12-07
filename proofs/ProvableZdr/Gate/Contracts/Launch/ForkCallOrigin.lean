import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Invert the recorded fork call on the selected attempt edge. A resume
could only explain this observation if PID 1 were blocked on syscall 57. -/
theorem fork_observation_origin {e : Edge} {c : Call}
    (observed : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 57) :
    (∃ answers, e.decision = .reply answers ∧
      ∃ ref : KernelData.PendingSyscall e.before.external pid1,
        e.before.external.pendingSyscall? pid1 = some ref ∧
        (Engine.syscallNumber ref.entry.context).toNat = 57) ∨
    (∃ answers t entry wait, e.decision = .resume pid1 answers ∧
      e.before.external.task? pid1 = some t ∧ t.phase = .blocked entry wait ∧
      (Engine.syscallNumber entry.context).toNat = 57) := by
  obtain ⟨s,d,u,es⟩ := e
  cases d <;> try contradiction
  case reply answers =>
    cases cur : s.external.current with
    | none => simp [Edge.call,cur] at observed
    | some tid =>
      cases found : s.external.pendingSyscall? tid with
      | none => simp [Edge.call,cur,found] at observed
      | some ref =>
        simp [Edge.call,cur,found] at observed
        subst c
        change tid = pid1 at who
        subst tid
        exact Or.inl ⟨answers,rfl,ref,found,nr⟩
  case resume tid answers =>
    cases found : s.external.task? tid with
    | none => simp [Edge.call,found] at observed
    | some t =>
      cases ph : t.phase <;> simp [Edge.call,found,ph] at observed
      subst c
      change tid = pid1 at who
      subst tid
      exact Or.inr ⟨answers,t,_,_,rfl,found,ph,nr⟩

end ProvableZdr.Gate.Proof
