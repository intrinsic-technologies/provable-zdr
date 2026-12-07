import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderedFields

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate

/-- The unaligned word read by MOVZX, before the formatter rotates its two bytes. -/
def rawFieldLength (req : ByteArray) (off : Nat) : BitVec 16 :=
  req[off + 1]!.toBitVec ++ req[off]!.toBitVec

def formatByte (b : UInt8) : UInt8 := if b == 0 || b == 10 then 32 else b

private theorem header {req : ByteArray} {off : Nat} (full : off + 2 ≤ req.size) :
    req.extract off (off + 2) = ⟨#[req[off]!, req[off+1]!]⟩ := by
  have sz : (req.extract off (off + 2)).size = 2 := by rw [ByteArray.size_extract]; omega
  apply ByteArray.ext_getElem (sz.trans rfl)
  intro i hi _
  rw [ByteArray.getElem_extract hi]
  have : i < 2 := by omega
  have h0 : off < req.size := by omega
  have h1 : off + 1 < req.size := by omega
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp [getElem!_pos, h0, h1, ByteArray.getElem_eq_getElem_data]

/-- Rotating the loaded word gives the big-endian length used by the specification. -/
theorem rotatedFieldLength {req : ByteArray} {off : Nat} (full : off + 2 ≤ req.size) :
    ((rawFieldLength req off).rotateLeft 8).toNat = Hpke.fromBE (req.extract off (off+2)) := by
  rw [header full]
  unfold rawFieldLength
  generalize req[off]! = b0
  generalize req[off+1]! = b1
  simp only [Hpke.fromBE, Standards.SECG.ECC.Encoding.octetsToNat, List.foldl_toArray,
    List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
  rw [BitVec.toNat_rotateLeft_eq_add, BitVec.toNat_append_eq_mul_add]
  have := b0.toNat_lt
  have := b1.toNat_lt
  change _ = 256 * b0.toNat + b1.toNat
  simp only [Nat.reduceMod, Nat.reducePow, Nat.reduceSub, UInt8.toNat_toBitVec]
  rw [show (b1.toNat * 256 + b0.toNat) / 256 = b1.toNat by omega, Nat.add_mul, Nat.mul_assoc,
    show 256 * 256 = 65536 by decide, Nat.add_assoc, Nat.mul_comm b1.toNat 65536, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  omega

theorem promptFieldLength {req : ByteArray} {off : Nat} (full : off + 512 ≤ req.size) :
    (promptField req off).size = min 510 ((rawFieldLength req off).rotateLeft 8).toNat := by
  rw [rotatedFieldLength (by omega)]
  simp only [promptField, ByteArray.size, Array.size_map]
  change (req.extract (off+2) (off+2+min 510 _)).size = _
  rw [ByteArray.size_extract]
  omega

theorem promptFieldByte {req : ByteArray} {off j : Nat} (bound : j < (promptField req off).size) :
    (promptField req off)[j]! = formatByte req[off+2+j]! := by
  rw [getElem!_pos (promptField req off) j bound, ByteArray.getElem_eq_getElem_data]
  simp only [promptField, Array.getElem_map, ← ByteArray.getElem_eq_getElem_data,
    ByteArray.getElem_extract]
  rw [getElem!_pos]
  rfl

end ProvableZdr.Gate.Proof.Sub.ChildSetup
