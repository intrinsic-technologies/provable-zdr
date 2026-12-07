import ProvableZdr.Gate.Proof.Crypto.Memory

namespace ProvableZdr.Gate.Proof.Crypto
open Spec Spec.Gate Prelude X86 X86.Machine

private def digit (n i : Nat) := UInt8.ofNat (n / 256^i % 256)

private theorem littleBytes_eight (n : Nat) : littleBytes 8 n =
    ⟨#[digit n 0, digit n 1, digit n 2, digit n 3, digit n 4, digit n 5, digit n 6, digit n 7]⟩ := by
  unfold littleBytes ByteArray.toList
  iterate 9 (rw [ByteArray.toList.loop]; simp only [be_size, Nat.reduceLT, Nat.reduceAdd, ite_true, ite_false, Nat.lt_irrefl])
  simp only [List.reverse_reverse, Standards.SECG.ECC.Encoding.natToOctets,
    ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_range, ite_true, Option.map_some, Option.getD_some, Nat.reduceLT, Nat.reduceSub, Nat.reducePow, Nat.div_one]
  simp [digit, octets]

theorem littleBytes_size (n : Nat) : (littleBytes 8 n).size = 8 := by
  rw [littleBytes_eight]
  rfl

/-- Encode the eight input bytes again after decoding them in increasing address order. -/
theorem littleBytes_of_fold (xs : List UInt8) (len : xs.length = 8) :
    littleBytes 8 (xs.foldr (fun b acc => acc*256+b.toNat) 0) = octets xs := by
  have getDigit (data : List UInt8) (i : Fin data.length) :
      digit (data.foldr (fun b acc => acc*256+b.toNat) 0) i = data[i] := by
    induction data with
    | nil => exact Fin.elim0 i
    | cons b rest ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [digit, Nat.add_mod, UInt8.ofNat_toNat]
      · let n := rest.foldr (fun b acc => acc*256+b.toNat) 0
        have low : b.toNat < 256 := b.toNat_lt
        have quotient : (n*256 + b.toNat) / 256 = n := by omega
        change UInt8.ofNat ((n*256+b.toNat)/256^(j.val+1)%256) = rest[j]
        rw [show 256 ^ (j.val+1) = 256 * 256^j.val by rw [Nat.pow_succ, Nat.mul_comm], ← Nat.div_div_eq_div_mul, quotient]
        exact ih j
  rw [littleBytes_eight]
  apply ByteArray.ext_getElem
  · simpa [octets, ByteArray.size] using len.symm
  · intro i hi _
    have range : i < 8 := hi
    have idx : i < xs.length := len.symm ▸ range
    have eq := getDigit xs ⟨i, idx⟩
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases cases with h | h | h | h | h | h | h | h <;> subst i <;>
      simpa [octets, ByteArray.getElem_eq_getElem_data] using eq

/-- An eight-byte gate word is the little-endian word loaded by the RAM interpreter. -/
theorem word64_of_bytes {ram : Ram} {a n : Nat}
    (h : (⟨a, (littleBytes 8 n).size⟩ : MemoryRegion).HasBytes ram (littleBytes 8 n)) :
    (⟨a, 8⟩ : MemoryRegion).Word64At ram (BitVec.ofNat 64 n) := by
  rw [littleBytes_eight] at h
  have cell (i : Nat) (hi : i < 8) :
      ram[addAddress (BitVec.ofNat 64 a) i]? = some (digit n i) := by
    rw [show addAddress (BitVec.ofNat 64 a) i = BitVec.ofNat 64 (a + i) from BitVec.ofNat_add_ofNat _ _]
    have entry := h.2 ⟨i, hi⟩
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases cases with h | h | h | h | h | h | h | h <;> subst i <;> exact entry
  refine ⟨rfl, ?_⟩
  simp only [loadBytes, loadBytes.loop, cell 0 (by decide), cell 1 (by decide), cell 2 (by decide),
    cell 3 (by decide), cell 4 (by decide), cell 5 (by decide), cell 6 (by decide), cell 7 (by decide), digit,
    Nat.reduceAdd, Nat.reducePow, UInt8.toNat_ofNat', Nat.mod_mod, Nat.div_one]
  apply congrArg Except.ok
  apply BitVec.toNat_inj.mp
  simp only [fromNat, BitVec.toNat_ofNat, Nat.reducePow]
  omega

end ProvableZdr.Gate.Proof.Crypto
