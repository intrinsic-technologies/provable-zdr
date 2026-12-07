import ProvableZdr.Gate.Contracts.Wire.WriteResumeAll
import ProvableZdr.Gate.Proof.WriteHistory
import ProvableZdr.Gate.Proof.WriteEmission

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser Contracts.Wire

/-- Census for the four writing sites. At REP, returning from the absolute
release sleep also advances the monitor before the first REP byte is sent. -/
def WritingSiteCalls : Prop :=
  ∀ h s w d u es, Invariant installed h s w → MachineInv s →
    NetworkDecision d = false → engineTurn s d = false → (gateSite h s d).writes →
    Engine.step P s d = .next u es → Emitting h s d →
    (∃ c, (Edge.mk s d u es).call = some c ∧ c.tid = pid1 ∧
      (c.nr = 1 ∨ (gateSite h s d = .reply ∧ c.nr = 230))) ∨ NotifyEdge s d

/-- The scalar case reads its reservation from the source invariant. -/
theorem writing_call_post {h s w d u es c site} (writes : Site.writes site)
    (inv : Invariant installed h s w) (mi : MachineInv s) (owner : siteAt h s = site)
    (history : PendingWriteHistory) (retained : WriteWaitDescriptorRetained)
    (step : Engine.step P s d = .next u es) (call : (Edge.mk s d u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 1) : GatePost site h s w d := by
  have source : (siteAt h s).writes := owner ▸ writes
  have hist := nonempty_at_wire_site inv (by intro boot; rw [boot] at source; simp [Site.writes] at source)
  obtain ⟨pre,issued,old,ch,f,next,b,j,p⟩ := (inv.endpoint.refined.wire hist).sending _ _ _ _ source call pid nr
  have record := history inv mi p step call pid nr
  cases d with
  | reply a =>
    obtain ⟨path⟩ := record
    exact first_write_reply_post inv mi owner p path step call pid nr
  | resume tid a =>
    obtain ⟨who,_⟩ := Contracts.Attempt.call_resume rfl call
    cases who.symm.trans pid
    exact resumed_write_post inv mi owner p step call pid nr record retained
  | _ => cases call

end ProvableZdr.Gate.Proof
