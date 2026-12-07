import ProvableZdr.Gate.Proof.Machine.PrefixDecisions
import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerStore
import ProvableZdr.Gate.Proof.CrossTaskRetryGrowth

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The actual stack-growth boundary keeps every pre-existing parent mapping and every
isolated byte below the source backing cursor. -/
theorem ParentReads.grow {k : KernelData} {id start count : Nat} {stack : AddressSpace.Mapping}
    (target : ValidGrowthTarget k id start count)
    (boundary : k.mappingAt? ⟨id⟩ ((start + count) * BackingStore.pageSize) = some stack) :
    ParentReads k (StackGrowth.grow k ⟨id⟩ start count stack.permissions stack.kind) :=
  of_pageStep (PageStep.retryGrowth boundary) (fun _ _ mapped _ => target.keeps_mapping boundary mapped)
    (fun _ safe _ bound => VM.stackGrowth_read_below _ _ _ _ _ _ _ _ safe.2.1 bound)

/-- Actual mapping boundaries and their certified targets transport prefix facts on a
retry in either address space. -/
theorem prefix_at_growth {k : KernelData} {sid start count stack} (pk : PrefixData k)
    (valid : ValidGrowthTarget k sid start count)
    (boundary : k.mappingAt? ⟨sid⟩ ((start + count) * BackingStore.pageSize) = some stack) :
    PrefixData (StackGrowth.grow k ⟨sid⟩ start count stack.permissions stack.kind) := by
  by_cases zero : sid = 0
  · subst sid
    exact (AvoidRel.grow_zero (Q := fun _ => True) boundary (fun _ => valid)).prefixData pk
  · exact (AvoidRel.grow_peer (fun _ => True) k (id := ⟨sid⟩) (fun eq => zero (congrArg AddressSpaceId.val eq))
      start count stack.permissions stack.kind).prefixData pk

end ProvableZdr.Gate.Proof.KernelFrame
