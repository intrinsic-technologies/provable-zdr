import ProvableZdr.Mallocng.ScratchDepth.FreePost
import ProvableZdr.Mallocng.ScratchDepth.Sites
import ProvableZdr.Mallocng.Malloc.ClassShape

namespace ProvableZdr.Mallocng.ScratchDepth

open X86 X86Proofs LinuxUser LinuxUserProofs Free

/-- The 1,264-byte FILE cannot select an alternative promoted size class. -/
theorem file_chosen_class {sc : Nat} (chosen : Malloc.ChosenClass 1264 sc) : sc = 21 := by
  have base : AllocSlot.parentClass ((1264+3)/16) = 21 := by decide +kernel
  rcases chosen with eq | ⟨_,_,even,_⟩
  · exact eq.trans base
  · rw [base] at even; contradiction

/-- Both group mmap sizing branches publish a nonzero map length. -/
theorem file_mapped_size {g : Meta} {sc count : Nat}
    (chosen : Malloc.ChosenClass 1264 sc) (sizing : Malloc.MappedSizing g sc count 1264) : g.maplen ≠ 0 := by
  rcases sizing with ⟨slots,pages⟩ | ⟨_,pages,_⟩
  · have pos : 0 < count := by omega
    rw [file_chosen_class chosen] at pages
    have units : sizeClass 21 = 84 := by decide
    rw [units] at pages
    omega
  · rw [pages]; decide

/-- At either FILE-free site, the two off-heap prompt bytes keep their exact
entry values. The two fixed non-stack ranges are the allocator context and errno. -/
theorem file_free_sentinels {c o rs Rule} (post : (mappedFreeSpec Rule).post c o rs)
    {B : BitVec 64} {offset : Nat} (site : offset = 152 ∨ offset = 120)
    (rsp : c.call.rsp = B - BitVec.ofNat 64 offset) (room : 1729 ≤ B.toNat)
    (low : B.toNat < Memory.userLimit)
    (external : ∀ j ∈ [1729,1217], let x := (B - BitVec.ofNat 64 j).toNat
      OffHeap c.H c.H x ∧ OutsideAll [(ctxAddr,ctxSize),(errnoAddr c.tp,4)] x) :
    memByte o.store (B-1729) = memByte c.call.mem (B-1729) ∧
    memByte o.store (B-1217) = memByte c.call.mem (B-1217) := by
  have below := free_site_sentinels site rsp room
  have keep (j : Nat) (hj : j ∈ [1729,1217]) (le : j ≤ B.toNat)
      (small : (B - BitVec.ofNat 64 j).toNat < (scratchBase c 112).toNat) :
      memByte o.store (B-BitVec.ofNat 64 j) = memByte c.call.mem (B-BitVec.ofNat 64 j) := by
    obtain ⟨off,out⟩ := external j hj
    apply post.2 _ (by rw [ProvableZdr.Llama2c.rsp_sub_toNat le]; omega) off
    intro w hw
    simp only [ownWrites,scratch,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact out _ (by simp)
    · exact out _ (by simp)
    · exact fun hit => (Nat.not_le_of_gt small) hit.1
  exact ⟨keep 1729 (by simp) room below.1,keep 1217 (by simp) (by omega) below.2⟩

end ProvableZdr.Mallocng.ScratchDepth
