import ProvableZdr.Llama2c.Basic.Common

/-! # Readability is per page

`Readable m a n` asks each of the `n` bytes for a mapping of the current
address space that allows reading, and `AddressSpace.mappingAt? a` is the
mapping of page `a / 4096`. An aligned eight-byte word lies in one page, so it
is readable as soon as one of its bytes is: word-at-a-time string routines
(`memchr`, `strlen`) may read past a NUL inside its word. -/

open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs

namespace ProvableZdr.Llama2c.Musl.Fmt

/-- Clearing the low three bits rounds down to a multiple of 8. -/
theorem toNat_and_not7 (a : BitVec 64) : (a &&& ~~~7#64).toNat = a.toNat / 8 * 8 := by
  have h : (a &&& ~~~7#64) = (a >>> 3) <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h3 : i < 3
    · have : (7#64).getLsbD i = true := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
      simp [this, h3]
    · have : (7#64).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 7 < 2 ^ 3)
          (Nat.pow_le_pow_right (by decide) (by omega)))]
        simp
      rw [this]
      simp [h3, hi, show 3 + (i - 3) = i by omega]
  rw [h, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := a.isLt
  rw [Nat.mod_eq_of_lt (by omega)]

/-- **The aligned word holding a readable byte is readable.** -/
theorem readable_word {m : KernelData} {a : BitVec 64} (h : Readable m a 1) :
    Readable m (a &&& ~~~7#64) 8 := by
  obtain ⟨low, acc⟩ := h
  have ul : Memory.userLimit = 2 ^ 47 := rfl
  have e := toNat_and_not7 a
  refine ⟨by rw [e]; rw [ul] at low ⊢; omega, fun i hi => ?_⟩
  obtain ⟨mp, hm, ha⟩ := acc 0 (by decide)
  refine ⟨mp, ?_, ha⟩
  have same : ((a &&& ~~~7#64).toNat + i) / BackingStore.pageSize = (a.toNat + 0) / BackingStore.pageSize := by
    show ((a &&& ~~~7#64).toNat + i) / 4096 = (a.toNat + 0) / 4096
    rw [e]; omega
  simp only [AddressSpace.mappingAt?] at hm ⊢
  rw [same]; exact hm

/-- An aligned address whose byte is readable starts a readable word. -/
theorem readable_aligned8 {m : KernelData} {x : BitVec 64} (h : Readable m x 1) (al : x.toNat % 8 = 0) :
    Readable m x 8 := by
  have w := readable_word h
  have e : x &&& ~~~7#64 = x := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_and_not7]; omega
  rwa [e] at w

end ProvableZdr.Llama2c.Musl.Fmt
