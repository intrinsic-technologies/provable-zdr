import ProvableZdr.Gate.Contracts.Receive.AttestDrawResume
import ProvableZdr.Gate.Contracts.Wire.AttestDrawPending

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser

/-- A reached PID 1 cannot be blocked in getrandom. Its first reply restores
user mode before the continuously saved call could become a wait. -/
theorem attest_draw_never_blocked (issued : SavedEntryIssue) {h s w task entry wait}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry wait)
    (draw : Engine.syscallNumber entry.context = 318) : False :=
  Contracts.Wire.draw_excludes_blocked issued
    (fun start p pending nr reply => (attest_draw_resume start p pending nr reply).1) inv mi found blocked draw

/-- Every completed PID-1 draw is an initial reply that restores the selected
user context. A resume would require a blocked getrandom entry. -/
theorem attest_draw_reply_active (issued : SavedEntryIssue) {h s w d u es c} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (draw : c.nr = 318) :
    (∃ a, d = .reply a) ∧ Control.selected u := by
  cases d with
  | reply answers =>
    obtain ⟨p,hit,nr,args,result⟩ := Contracts.Attempt.call_reply rfl call
    clear args result
    revert p hit nr
    rw [pid]
    intro p hit nr
    exact ⟨⟨answers,rfl⟩,(attest_draw_resume inv p hit (BitVec.toNat_inj.mp (nr.symm.trans draw)) step).1⟩
  | resume tid answers =>
    obtain ⟨owner,task,entry,wait,found,blocked,nr,_,_⟩ := Contracts.Attempt.call_resume rfl call
    cases owner.symm.trans pid
    exact (attest_draw_never_blocked issued inv mi found blocked (BitVec.toNat_inj.mp (nr.symm.trans draw))).elim
  | _ => cases call

end ProvableZdr.Gate.Proof.Receive
