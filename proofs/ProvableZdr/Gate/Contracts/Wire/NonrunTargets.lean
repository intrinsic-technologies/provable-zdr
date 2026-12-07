import ProvableZdr.Gate.Contracts.Wire.Nonrun

namespace ProvableZdr.Gate.Proof.GateCase
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

theorem no_child_nonrun {h s w} (inv : Invariant installed h s w)
    (empty : outstandingChild h = none) :
    (∀ tid, tid ≠ pid1 → Quiet h s w (.schedule tid)) ∧
      (∀ pid, Quiet h s w (.reapExternal pid)) := by
  constructor
  · intro tid other
    apply nonrun_decisions inv (.reject (.schedule ?_))
    cases lookup : s.external.task? tid with
    | none => rfl
    | some task =>
      have mem : tid ∈ s.external.tasks := Std.TreeMap.mem_iff_isSome_getElem?.mpr
        (show (s.external.task? tid).isSome = true by rw [lookup]; rfl)
      have present := (inv.endpoint.refined.lifetime.domain.task tid mem).resolve_left other
      rw [empty] at present
      contradiction
  · intro pid
    exact nonrun_decisions inv (.reject (no_external_reap inv pid
      (fun t present => by rw [empty] at present; contradiction)))

end ProvableZdr.Gate.Proof.GateCase
