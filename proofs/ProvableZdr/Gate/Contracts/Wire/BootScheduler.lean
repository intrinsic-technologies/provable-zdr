import ProvableZdr.Gate.Contracts.Wire.NonrunTargets

namespace ProvableZdr.Gate.Proof.GateCase
open Spec Spec.Gate LinuxUser

/-- An actual boot prefix without a PID-1 fork has no peer to schedule
and no external zombie to reap, including within the gate_main child window. -/
theorem boot_scheduler {h s w} (inv : Invariant installed h s w)
    (noFork : ∀ e ∈ h, ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 57) :
    (∀ tid, tid ≠ pid1 → Quiet h s w (.schedule tid)) ∧
      (∀ pid, Quiet h s w (.reapExternal pid)) := by
  apply no_child_nonrun inv
  have reached := inv.reached
  clear inv
  induction reached with
  | boot => rfl
  | @snoc hist before decision after events prior step ih =>
    let e := Edge.mk before decision after events
    have old := ih (fun x mem => noFork x (List.mem_append_left _ mem))
    rw [outstandingChild_snoc,old]
    change childAfter none e = none
    cases call : e.call with
    | none => simp [childAfter,call]
    | some c =>
      have exclude := noFork e (by simp [e]) c call
      simp only [childAfter,call]
      split
      · rfl
      · split <;> simp_all

end ProvableZdr.Gate.Proof.GateCase
