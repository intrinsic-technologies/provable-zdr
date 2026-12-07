import ProvableZdr.Gate.Contracts.Wire.AttestReturnWire

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-- Returning to the write wrapper introduces no new release site, whether
the return context is live or saved on PID 1. -/
theorem send_return_site {h : List Edge} {e : Edge} {value}
    (cut : ReturningCut e.after 0x400170 value) :
    siteAt (h ++ [e]) e.after = siteAt h e.before := by
  have none : enterSite e.after = none := by
    cases cut with
    | live active rip _ =>
      unfold enterSite
      simp [active.1,active.2,rip,ReleasePC.failHeaders]
      all_goals decide
    | parked away _ _ _ _ => simp [enterSite,away]
  simp [siteAt, none, List.foldl_append]

private theorem parked_no_call {s d u es c t ctx}
    (away : s.external.current ≠ some pid1) (found : s.external.task? pid1 = some t)
    (parked : t.phase = .parked ctx) (call : (Edge.mk s d u es).call = some c) : c.tid ≠ pid1 := by
  cases d <;> try contradiction
  case reply =>
    cases cur : s.external.current with
    | none => simp [Edge.call,cur] at call
    | some tid =>
      cases pend : s.external.pendingSyscall? tid <;> simp [Edge.call,cur,pend] at call
      subst c
      intro same
      exact away (same ▸ cur)
  case resume tid answers =>
    by_cases eq : tid = pid1
    · subst tid
      simp [Edge.call,found,parked] at call
    · cases ht : s.external.task? tid with
      | none => simp [Edge.call,ht] at call
      | some task =>
        cases ph : task.phase <;> simp [Edge.call,ht,ph] at call
        subst c
        exact eq

/-- A parked PID 1 has no fresh wire syscall and the dispatcher has not
installed its return registers. The attestation history persists across the edge. -/
theorem wire_at_parked_return {m h s v t ctx}
    (away : s.external.current ≠ some pid1) (found : s.external.task? pid1 = some t)
    (parked : t.phase = .parked ctx)
    (attest : ∀ key, siteAt h s ∈ [.attest,.document,.readFrame,.fail] →
      ((monAt m h).session.phase = .load key ∨ ∃ g, (monAt m h).session.phase = .sending g (.load key)) →
      AttestedKey m h s key) : WireRefinement m h s v := by
  have inactive : ¬ gateUser s := fun a => away a.1
  constructor
  · exact fun _ a => (inactive a).elim
  · intro d u es c edge _ call pid _
    exact (parked_no_call away found parked call pid).elim
  · exact fun a => (inactive a).elim
  · intro d u es c edge _ call pid _
    exact (parked_no_call away found parked call pid).elim
  · exact fun a => (inactive a).elim
  · exact fun a => (inactive a).elim
  · exact fun a => (inactive a).elim
  · exact fun a => (inactive a).elim
  · exact fun a => (inactive a).elim
  · exact attest

end ProvableZdr.Gate.Contracts.Wire
