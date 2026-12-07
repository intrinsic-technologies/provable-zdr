import ProvableZdr.Gate.Census.Prov.Successors

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1600000 in
/-- Equality checks both directions of coverage, each concrete successor,
the order of switch arms, and the presence of saved continuations. -/
theorem measured : successors = All.allEntries.map
    (fun p => (p.1.toNat, flowOf p.1.toNat p.2)) := by decide +kernel

set_option maxRecDepth 65536 in
theorem closed : successors.all (fun p => p.2.closedAt retirementRank p.1) = true := by decide +kernel

theorem closed_of_row {pc : BitVec 64} {kind : StepKind}
    (mem : (pc, kind) ∈ All.allEntries) : (flowOf pc.toNat kind).closedAt retirementRank pc.toNat = true := by
  apply List.all_eq_true.mp closed (pc.toNat, flowOf pc.toNat kind)
  rw [measured]
  exact List.mem_map.mpr ⟨(pc, kind), mem, rfl⟩

end ProvableZdr.Gate.Proof.Census.Prov
