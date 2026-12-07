import ProvableZdr.Gate.Proof.CrossTaskRetryGrowth

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Instruction faults and syscall retries grow from the same upper mapping.
The mapping fixes both the permissions and the backing kind of the new interval. -/
theorem growth_source {k : KernelData} {sid limits addr start count perm kind}
    (outcome : StackGrowth.outcome k sid limits addr = .grows start count perm kind) :
    ∃ m, k.mappingAt? sid ((start + count) * BackingStore.pageSize) = some m ∧
      m.permissions = perm ∧ m.kind = kind := by
  unfold StackGrowth.outcome at outcome
  split at outcome <;> try contradiction
  rename_i sp found
  try dsimp only at outcome
  split at outcome <;> try contradiction
  split at outcome <;> try contradiction
  rename_i top m above
  try dsimp only at outcome
  split at outcome <;> try contradiction
  split at outcome <;> try contradiction
  cases outcome
  obtain ⟨lookup, greater, _⟩ := (VM.entryGT_iff _ _ _ _).mp above
  rw [LinuxUserProofs.Memory.getElem?_mappings] at lookup
  refine ⟨m, ?_, rfl, rfl⟩
  have endPage : addr / BackingStore.pageSize + (top - addr / BackingStore.pageSize) = top := by omega
  simpa only [KernelData.mappingAt?, found, Option.bind_some, AddressSpace.mappingAt?, endPage,
    Nat.mul_div_cancel _ (by decide : 0 < BackingStore.pageSize)] using lookup

/-- Parent-page origins for the stack selected by an instruction fault. -/
theorem parentGrowth : PageStep.ParentGrowthSel := by
  intro k limits addr start n perm kind outcome a pb page
  obtain ⟨m, upper, rfl, rfl⟩ := growth_source outcome
  exact PageStep.growth_parent_origin upper page

end ProvableZdr.Gate.Proof.KernelFrame
