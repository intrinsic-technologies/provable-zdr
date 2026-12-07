import ProvableZdr.Mallocng.Contracts

namespace ProvableZdr.Mallocng.Free
open X86 LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (KeptBytes)

/-- At every address free leaves the entry mapping unchanged or removes it. -/
def RetiredPages (entry final : KernelData) : Prop :=
  ∀ x, (Memory.space final).mappingAt? x = (Memory.space entry).mappingAt? x ∨
    (Memory.space final).mappingAt? x = none

theorem RetiredPages.ofKept {entry final W} (h : KeptBytes entry final W) : RetiredPages entry final :=
  fun _ => .inl (by rw [h.space])

/-- The retired-address premise of the mapper follows for any returned heap.
    The entry invariant already separates the old region from inode pages. -/
theorem RetiredPages.retired {c o H depth request} (pages : RetiredPages c.call.mem o.store)
    (pre : HeapInv c.E c.call.mem c.H) (post : HeapPost c o H depth request) :
    ∀ x, (∃ r ∈ c.H.regions, r.base.toNat ≤ x ∧ x < r.base.toNat + r.len) →
      (∀ r ∈ H.regions, ¬(r.base.toNat ≤ x ∧ x < r.base.toNat + r.len)) →
      ∀ pg off, pg ∈ o.store.fileSystem.pages → Memory.location (Memory.space o.store) x ≠ some (pg,off) := by
  rintro x ⟨r,hr,lo,hi⟩ _ pg off member loc
  rw [post.frame.fileSystem] at member
  unfold Memory.location AddressSpace.resolve at loc
  rcases pages x with unchanged | removed
  · rw [unchanged] at loc
    exact pre.2.2.noFile r hr x lo hi pg off loc member
  · rw [removed] at loc
    contradiction

end ProvableZdr.Mallocng.Free
