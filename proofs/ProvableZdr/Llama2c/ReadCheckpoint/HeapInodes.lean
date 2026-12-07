import ProvableZdr.Llama2c.ReadCheckpoint.LaunchPages
import ProvableZdr.Mallocng.Contracts

namespace ProvableZdr.Llama2c.ReadCheckpoint
open LinuxUser LinuxUserProofs Mallocng

/-- The heap contract discharges live and unchanged virtual addresses.
    The remaining premise is restricted to retired heap addresses. -/
def RetiredPages {c o H depth request} (_post : HeapPost c o H depth request) : Prop :=
  ∀ x, (∃ r∈c.H.regions, r.base.toNat≤x ∧ x<r.base.toNat+r.len) →
    (∀ r∈H.regions, ¬(r.base.toNat≤x ∧ x<r.base.toNat+r.len)) →
    ∀ pg off, pg∈o.store.fileSystem.pages → Memory.location (Memory.space o.store) x≠some (pg,off)

/-- The live regions are separated by the returned invariant and addresses
    outside both heaps are framed. Only a retired region needs A's new fact. -/
theorem InodesUnmapped.afterHeap {c o H depth request} (old : InodesUnmapped c.call.mem)
    (post : HeapPost c o H depth request)
    /- A: heap file-page separation -/
    (retired : ∀ x, (∃ r∈c.H.regions, r.base.toNat≤x ∧ x<r.base.toNat+r.len) →
      (∀ r∈H.regions, ¬(r.base.toNat≤x ∧ x<r.base.toNat+r.len)) →
      ∀ pg off, pg∈o.store.fileSystem.pages → Memory.location (Memory.space o.store) x≠some (pg,off)) :
    InodesUnmapped o.store := by
  intro x pg off member loc
  by_cases live : ∃ r∈H.regions, r.base.toNat≤x ∧ x<r.base.toNat+r.len
  · obtain ⟨r,inside,lo,hi⟩ := live
    exact post.inv.2.2.noFile r inside x lo hi pg off loc member
  · have outside : ∀ r∈H.regions, ¬(r.base.toNat≤x ∧ x<r.base.toNat+r.len) := fun r hr h => live ⟨r,hr,h⟩
    by_cases gone : ∃ r∈c.H.regions, r.base.toNat≤x ∧ x<r.base.toNat+r.len
    · exact retired x gone outside pg off member loc
    · have unchanged := post.mappingAt_of_offHeap (x:=x) (by
        intro r hr h
        rcases List.mem_append.mp hr with a|b
        · exact gone ⟨r,a,h⟩
        · exact outside r b h)
      unfold Memory.location AddressSpace.resolve at loc
      rw [unchanged] at loc
      exact old x pg off (post.frame.files.1 ▸ member) loc

end ProvableZdr.Llama2c.ReadCheckpoint
