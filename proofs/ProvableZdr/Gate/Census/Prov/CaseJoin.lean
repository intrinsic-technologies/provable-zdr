import ProvableZdr.Gate.Census.Prov.Facts

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine

/-- Combine independent columns within an alternative, retaining the
association between a return word and that caller's saved registers. -/
def Case.join (a b : Case) : Case where
  values := a.values ++ b.values
  stores := a.stores ++ b.stores
  buffers := a.buffers ++ b.buffers

theorem Case.join_iff {a b : Case} {h s ctx} :
    (a.join b).Holds h s ctx ↔ a.Holds h s ctx ∧ b.Holds h s ctx := by
  simp only [Case.join, Case.Holds, List.mem_append]
  grind

end ProvableZdr.Gate.Proof.Census.Prov
