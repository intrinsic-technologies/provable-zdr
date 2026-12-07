import ProvableZdr.Gate.Proof.WriteSiteCases
import ProvableZdr.Gate.Proof.CallActor
import ProvableZdr.Gate.Contracts.Wire.SiteCallOrigin

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser Contracts.Wire CallSetup

/-- At a measured syscall instruction owned by a writing site, PID 1 is
either in the write wrapper or in REP's absolute release sleep wrapper. -/
def WritingSiteIssues : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s →
    (siteAt h s).writes → s.RIP ∈ syscallPCs →
    s.RIP = 0x40016e ∨ (siteAt h s = .reply ∧ s.RIP = 0x400349)

/-- Transfer the instruction census to both initial replies and retries.
The owner site is recovered at the original SYSCALL across all intervening kernel decisions. -/
theorem writing_site_calls_of_issues (issues : WritingSiteIssues)
    (introduces : ∀ {h s w entry pre issue delay}, Invariant installed h s w →
      Contracts.Reply.EntryInterval h entry pre issue delay →
      ∃ pc, parentInstruction issue = some pc ∧ entry.returnPoint.rip = pc + 2)
    (noCall : ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
      NetworkDecision d = false → engineTurn s d = false → (gateSite h s d).writes →
      Engine.step P s d = .next u es → (Edge.mk s d u es).call = none → ¬ Emitting h s d ∨ NotifyEdge s d) :
    WritingSiteCalls := by
  intro h s w d u es inv mi network turn writes step emits
  cases observed : (Edge.mk s d u es).call with
  | none =>
    rcases noCall inv mi network turn writes step observed with quiet | notify
    · exact (quiet emits).elim
    · exact .inr notify
  | some c =>
    have actor := call_actor observed
    have pid : c.tid = pid1 := by
      apply Classical.byContradiction
      intro other
      have tag : gateSite h s d = .launch := by simp [gateSite,actor,other]
      exact (Site.writes_ne_launch writes) tag
    have owner : siteAt h s = gateSite h s d := gateSite_parent_of_ne_launch rfl (Site.writes_ne_launch writes)
    obtain ⟨pre,issue,_,v,pc,_,atIssue,tag,_,active,atPC,registers⟩ :=
      site_call_origin inv mi observed pid (fun interval => introduces inv interval)
    have written : (siteAt pre issue.before).writes := (tag.trans owner) ▸ writes
    have static := issues atIssue active written (atPC ▸ registers.site)
    have table : ∀ row ∈ Coverage.syscallRows,
        (row.1 = 0x40016e → row.2 = 1) ∧ (row.1 = 0x400349 → row.2 = 230) := by decide +kernel
    refine .inl ⟨c,rfl,pid,?_⟩
    rcases static with write | ⟨reply,sleep⟩
    · exact .inl ((table _ registers.row).1 (congrArg BitVec.toNat (atPC.symm.trans write)))
    · exact .inr ⟨(tag.trans owner).symm.trans reply,
        (table _ registers.row).2 (congrArg BitVec.toNat (atPC.symm.trans sleep))⟩

end ProvableZdr.Gate.Proof
