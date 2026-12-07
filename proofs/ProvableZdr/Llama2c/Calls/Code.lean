import ProvableZdr.Llama2c.Img.Image

/-!
# The image's code lies below the user limit

A copy of `Mallocng.AM.code_bounds` (A's `AllocMeta/Reserve.lean`, not imported here: that module
is heavy and not on Setup's dependency path).
-/

namespace ProvableZdr.Llama2c.Calls
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img

/-! ## The image's code -/

private theorem mem_codeRange : ∀ {l : List UInt8} {base : BitVec 64} {x : BitVec 64 × UInt8},
    x ∈ codeRange base l → ∃ i, i < l.length ∧ x.1 = base + BitVec.ofNat 64 i
  | [], _, _, h => by simp [codeRange] at h
  | b :: l, base, x, h => by
    simp only [codeRange, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨i, hi, e⟩ := mem_codeRange h
      refine ⟨i + 1, by simpa using hi, ?_⟩
      rw [e, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1 : BitVec 64)]
      rfl

/-- **The image's code lies at `0x401000` and above, in `load1.bin`'s 69,718 bytes.** -/
theorem code_bounds : ∀ x ∈ image.code, 0x401000 ≤ x.1.toNat ∧ x.1.toNat < 0x401000 + 69718 := by
  intro x hx
  change x ∈ [load1Section].flatMap Prelude.ImageSection.toCodeMap at hx
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  obtain ⟨i, hi, e⟩ := mem_codeRange hx
  have hs : load1Section.bytes.toList.length = 69718 := by
    unfold Prelude.Bytes.Chunked.toList Prelude.Bytes.Chunked.toListFrom
    rw [List.length_map, List.length_range']
    rfl
  rw [hs] at hi
  rw [e]
  change 0x401000 ≤ (BitVec.ofNat 64 0x401000 + BitVec.ofNat 64 i).toNat ∧
    (BitVec.ofNat 64 0x401000 + BitVec.ofNat 64 i).toNat < 0x401000 + 69718
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem code_low : ∀ x ∈ image.code, x.1.toNat < Memory.userLimit := fun x hx => by
  have := code_bounds x hx; unfold Memory.userLimit; omega


end ProvableZdr.Llama2c.Calls
