import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Contracts
import X86Proofs.Program.ReadWrite.Bytes
import X86Proofs.Instructions.Bswap.Operation

/-! # `Dec::head`: the value of each branch against `cborHead`

The arithmetic half of `headLeg`. `Dec::head` (`0x405e70`) reads the initial byte `h` at `pos`,
splits it into the major `h >>> 5` and the additional information `ai = h &&& 0x1f`, and then
* `ai < 24`: value `ai`, next position `pos + 1`;
* `ai = 24`: value the byte at `pos + 1`, next `pos + 2`;
* `ai = 25, 26, 27`: value the big-endian word of `2, 4, 8` bytes from `pos + 1` (a little-endian
  load followed by `rol ax, 8` / `bswap eax` / `bswap rax`), next `pos + 1 + 2 ^ (ai - 24)`.

Each is the Spec's `cborHead raw pos major` (`cborHead_small`, `cborHead_long`) with the
big-endian value written as the machine computes it (`fromBE_one`, `rol16_fromBE`,
`bswap32_fromBE`, `bswap64_fromBE`). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate X86Proofs

set_option quotPrecheck false
local notation "CborHead" => privconst% ProvableZdr.Spec.Gate.Wire ProvableZdr.Spec.Gate.cborHead

/-- `cborHead`, unfolded. -/
theorem cborHead_eq (b : ByteArray) (pos major : Nat) : CborHead b pos major = (do
    let h := (← b.data[pos]?).toNat
    guard (h / 32 == major)
    let ai := h % 32
    if ai < 24 then return (ai, pos + 1)
    guard (ai ≤ 27)
    let next := pos + 1 + 2 ^ (ai - 24)
    guard (next ≤ b.size)
    return (Hpke.fromBE (b.extract (pos + 1) next), next)) := rfl

/-- A short head: the additional information is the value. -/
theorem cborHead_small {b : ByteArray} {pos : Nat} (hp : pos < b.size)
    (small : b[pos].toNat % 32 < 24) :
    CborHead b pos (b[pos].toNat / 32) = some (b[pos].toNat % 32, pos + 1) := by
  rw [cborHead_eq]
  have get : b.data[pos]? = some b[pos] := by
    simp [ByteArray.getElem_eq_getElem_data, Array.getElem?_eq_getElem (show pos < b.data.size from hp)]
  simp [get, small, guard, pure]

/-- A long head with `ai = 24 + k`: the big-endian value of the `2 ^ k` following bytes. -/
theorem cborHead_long {b : ByteArray} {pos k : Nat} (hp : pos < b.size)
    (ai : b[pos].toNat % 32 = 24 + k) (hk : k < 4) (room : pos + 1 + 2 ^ k ≤ b.size) :
    CborHead b pos (b[pos].toNat / 32) =
      some (Hpke.fromBE (b.extract (pos + 1) (pos + 1 + 2 ^ k)), pos + 1 + 2 ^ k) := by
  rw [cborHead_eq]
  have get : b.data[pos]? = some b[pos] := by
    simp [ByteArray.getElem_eq_getElem_data, Array.getElem?_eq_getElem (show pos < b.data.size from hp)]
  have le : b[pos].toNat % 32 ≤ 27 := by omega
  simp [get, ai, guard, pure, room, show ¬ (24 + k < 24) by omega, show 24 + k ≤ 27 by omega]

/-! ### Big-endian values of short windows -/

theorem extract_one {b : ByteArray} {a : Nat} (room : a + 1 ≤ b.size) :
    b.extract a (a + 1) = ⟨#[b[a]]⟩ := by
  apply ByteArray.ext
  apply Array.ext
  · simp; omega
  · intro i h1 h2
    have : i = 0 := by simp at h2; omega
    subst this
    simp [ByteArray.getElem_eq_getElem_data]

theorem extract_two {b : ByteArray} {a : Nat} (room : a + 2 ≤ b.size) :
    b.extract a (a + 2) = ⟨#[b[a], b[a+1]]⟩ := by
  apply ByteArray.ext
  apply Array.ext
  · simp; omega
  · intro i h1 h2
    have : i < 2 := by simpa using h2
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp [ByteArray.getElem_eq_getElem_data]

theorem extract_four {b : ByteArray} {a : Nat} (room : a + 4 ≤ b.size) :
    b.extract a (a + 4) = ⟨#[b[a], b[a+1], b[a+2], b[a+3]]⟩ := by
  apply ByteArray.ext
  apply Array.ext
  · simp; omega
  · intro i h1 h2
    have : i < 4 := by simpa using h2
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp [ByteArray.getElem_eq_getElem_data]

theorem extract_eight {b : ByteArray} {a : Nat} (room : a + 8 ≤ b.size) :
    b.extract a (a + 8) =
      ⟨#[b[a], b[a+1], b[a+2], b[a+3], b[a+4], b[a+5], b[a+6], b[a+7]]⟩ := by
  apply ByteArray.ext
  apply Array.ext
  · simp; omega
  · intro i h1 h2
    have : i < 8 := by simpa using h2
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ByteArray.getElem_eq_getElem_data]

theorem fromBE_one (x0 : UInt8) : Hpke.fromBE ⟨#[x0]⟩ = x0.toNat := by
  simp [Hpke.fromBE, Standards.SECG.ECC.Encoding.octetsToNat]

theorem fromBE_two (x0 x1 : UInt8) : Hpke.fromBE ⟨#[x0, x1]⟩ = 256 * x0.toNat + x1.toNat := by
  simp [Hpke.fromBE, Standards.SECG.ECC.Encoding.octetsToNat]

theorem fromBE_four (x0 x1 x2 x3 : UInt8) :
    Hpke.fromBE ⟨#[x0, x1, x2, x3]⟩ =
      256 * (256 * (256 * x0.toNat + x1.toNat) + x2.toNat) + x3.toNat := by
  simp [Hpke.fromBE, Standards.SECG.ECC.Encoding.octetsToNat]

theorem fromBE_eight (x0 x1 x2 x3 x4 x5 x6 x7 : UInt8) :
    Hpke.fromBE ⟨#[x0, x1, x2, x3, x4, x5, x6, x7]⟩ =
      256 * (256 * (256 * (256 * (256 * (256 * (256 * x0.toNat + x1.toNat) + x2.toNat) +
        x3.toNat) + x4.toNat) + x5.toNat) + x6.toNat) + x7.toNat := by
  simp [Hpke.fromBE, Standards.SECG.ECC.Encoding.octetsToNat]

/-- A 32-bit value from its four stored bytes. -/
theorem toNat_bytes32 (v : BitVec 32) :
    v.toNat = (storedByte v 0).toNat + 256 * ((storedByte v 1).toNat +
      256 * ((storedByte v 2).toNat + 256 * (storedByte v 3).toNat)) := by
  have := v.isLt
  simp only [storedByte, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  omega

/-- A 64-bit value from its eight stored bytes. -/
theorem toNat_bytes64 (v : BitVec 64) :
    v.toNat = (storedByte v 0).toNat + 256 * ((storedByte v 1).toNat +
      256 * ((storedByte v 2).toNat + 256 * ((storedByte v 3).toNat + 256 * ((storedByte v 4).toNat +
      256 * ((storedByte v 5).toNat + 256 * ((storedByte v 6).toNat +
      256 * (storedByte v 7).toNat)))))) := by
  have := v.isLt
  simp only [storedByte, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  omega

/-- `rol ax, 8` of a little-endian 16-bit load is the big-endian value of its two bytes. -/
theorem rol16_fromBE (w : BitVec 16) {b : ByteArray} {a : Nat} (room : a + 2 ≤ b.size)
    (b0 : storedByte w 0 = b[a]) (b1 : storedByte w 1 = b[a+1]) :
    (w.rotateLeft 8).toNat = Hpke.fromBE (b.extract a (a + 2)) := by
  rw [extract_two room, fromBE_two, BitVec.toNat_rotateLeft_eq_add, ← b0, ← b1]
  have lt := w.isLt
  have e0 : (storedByte w 0).toNat = w.toNat % 256 := by
    simp [storedByte, UInt8.toNat_ofNat']
  have e1 : (storedByte w 1).toNat = w.toNat / 256 % 256 := by
    simp [storedByte, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  rw [e0, e1]
  change (w.toNat * 2 ^ 8 + w.toNat / 2 ^ 8) % 2 ^ 16 = _
  have hi : w.toNat / 256 < 256 := by omega
  have split : w.toNat * 2 ^ 8 + w.toNat / 2 ^ 8 =
      (256 * (w.toNat % 256) + w.toNat / 256 % 256) + 2 ^ 16 * (w.toNat / 256) := by
    simp only [Nat.reducePow, Nat.mod_eq_of_lt hi]
    omega
  rw [split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega)]

/-- `bswap` of a little-endian 32-bit load is the big-endian value of its four bytes. -/
theorem bswap32_fromBE (w : BitVec 32) {b : ByteArray} {a : Nat} (room : a + 4 ≤ b.size)
    (bytes : ∀ i (h : i < 4), storedByte w i = b[a + i]'(by omega)) :
    (bswapSpec w).toNat = Hpke.fromBE (b.extract a (a + 4)) := by
  rw [extract_four room, fromBE_four, toNat_bytes32 (bswapSpec w)]
  simp only [storedByte_bswapSpec w (show 0 < 32 / 8 by decide), storedByte_bswapSpec w (show 1 < 32 / 8 by decide),
    storedByte_bswapSpec w (show 2 < 32 / 8 by decide), storedByte_bswapSpec w (show 3 < 32 / 8 by decide)]
  simp only [show 32 / 8 - 1 - 0 = 3 by rfl, show 32 / 8 - 1 - 1 = 2 by rfl,
    show 32 / 8 - 1 - 2 = 1 by rfl, show 32 / 8 - 1 - 3 = 0 by rfl]
  rw [bytes 0 (by decide), bytes 1 (by decide), bytes 2 (by decide), bytes 3 (by decide)]
  simp only [Nat.add_zero]
  omega

/-- `bswap` of a little-endian 64-bit load is the big-endian value of its eight bytes. -/
theorem bswap64_fromBE (w : BitVec 64) {b : ByteArray} {a : Nat} (room : a + 8 ≤ b.size)
    (bytes : ∀ i (h : i < 8), storedByte w i = b[a + i]'(by omega)) :
    (bswapSpec w).toNat = Hpke.fromBE (b.extract a (a + 8)) := by
  rw [extract_eight room, fromBE_eight, toNat_bytes64 (bswapSpec w)]
  simp only [storedByte_bswapSpec w (show 0 < 64 / 8 by decide), storedByte_bswapSpec w (show 1 < 64 / 8 by decide),
    storedByte_bswapSpec w (show 2 < 64 / 8 by decide), storedByte_bswapSpec w (show 3 < 64 / 8 by decide),
    storedByte_bswapSpec w (show 4 < 64 / 8 by decide), storedByte_bswapSpec w (show 5 < 64 / 8 by decide),
    storedByte_bswapSpec w (show 6 < 64 / 8 by decide), storedByte_bswapSpec w (show 7 < 64 / 8 by decide)]
  simp only [show 64 / 8 - 1 - 0 = 7 by rfl, show 64 / 8 - 1 - 1 = 6 by rfl,
    show 64 / 8 - 1 - 2 = 5 by rfl, show 64 / 8 - 1 - 3 = 4 by rfl, show 64 / 8 - 1 - 4 = 3 by rfl,
    show 64 / 8 - 1 - 5 = 2 by rfl, show 64 / 8 - 1 - 6 = 1 by rfl, show 64 / 8 - 1 - 7 = 0 by rfl]
  rw [bytes 0 (by decide), bytes 1 (by decide), bytes 2 (by decide), bytes 3 (by decide),
    bytes 4 (by decide), bytes 5 (by decide), bytes 6 (by decide), bytes 7 (by decide)]
  simp only [Nat.add_zero]
  omega

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
