import ProvableZdr.Mallocng.View

/-! Class-stride and de Bruijn lookups for `alloc_slot`. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86Proofs LinuxUser LinuxUserProofs

theorem debruijn_load {E H m} (mem : HeapMem E m H) (i : Nat) (hi : i < 32) :
    Readable m (debruijnAddr + BitVec.ofNat 64 i) 1 ∧
      memLoad m (debruijnAddr + BitVec.ofNat 64 i) 8 = BitVec.ofNat 8 (debruijn32.getD i 0) := by
  have member : (⟨debruijnAddr + BitVec.ofNat 64 i, 1, BitVec.ofNat 64 (debruijn32.getD i 0)⟩ :
      Field) ∈ H.fields := by
    have byte : (⟨debruijnAddr + BitVec.ofNat 64 i, 1, BitVec.ofNat 64 (debruijn32.getD i 0)⟩ :
        Field) ∈ (List.range 32).map (fun j =>
          ⟨debruijnAddr + BitVec.ofNat 64 j, 1, BitVec.ofNat 64 (debruijn32.getD j 0)⟩) :=
      List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
    simp only [HeapState.fields, rodataFields, List.mem_append, byte, or_true, true_or]
  obtain ⟨r, val⟩ := mem.fields _ member
  exact ⟨r, val.trans (by simp)⟩

theorem class_load {E H m} (mem : HeapMem E m H) (i : Nat) (hi : i < 48) :
    Readable m (sizeClassesAddr + BitVec.ofNat 64 (2 * i)) 2 ∧
    memLoad m (sizeClassesAddr + BitVec.ofNat 64 (2 * i)) 16 = BitVec.ofNat 16 (sizeClass i) := by
  obtain ⟨r, val⟩ := mem.fields _ (H.mem_fields_class hi)
  exact ⟨r, val.trans setWidth_class⟩

end ProvableZdr.Mallocng.AllocSlot
