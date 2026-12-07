import ProvableZdr.Spec.Gate.Hpke
import Hkdf.Spec.Program

namespace ProvableZdr.Gate.Proof.Crypto
open Spec.Gate Hkdf.Spec Hkdf.Spec.Program Standards.RFC

/-- The extract entry uses two pointer tables. The expand entry takes Rust slices.
Both contracts concatenate the slices in increasing table index. -/
def extractInputs (p : Vector (BitVec 64) 4) (suite : ByteArray) (label : String)
    (ikm : ByteArray) : Array Input :=
  #[⟨p[0], "HPKE-v1".toUTF8⟩, ⟨p[1], suite⟩, ⟨p[2], label.toUTF8⟩, ⟨p[3], ikm⟩]

def expandInputs (p : Vector (BitVec 64) 5) (suite : ByteArray) (label : String)
    (info : ByteArray) (n : Nat) : Array Input :=
  #[⟨p[0], Hpke.be 2 n⟩, ⟨p[1], "HPKE-v1".toUTF8⟩, ⟨p[2], suite⟩,
    ⟨p[3], label.toUTF8⟩, ⟨p[4], info⟩]

private theorem defaultSalt_extract (ikm : ByteArray) :
    HKDF.extract .sha256 (RFC5869.defaultSalt .sha256) ikm = HKDF.extract .sha256 .empty ikm := by
  let pad (key : ByteArray) (v : UInt8) : ByteArray :=
    ⟨(Array.range 64).map fun i => key.data[i]?.getD 0 ^^^ v⟩
  have pads (v : UInt8) : pad (RFC5869.defaultSalt .sha256) v = pad .empty v := by
    apply ByteArray.ext
    apply Array.map_congr_left
    intro i _
    change ((Array.replicate 32 (0 : UInt8))[i]?.getD 0 ^^^ v) = ((#[] : Array UInt8)[i]?.getD 0 ^^^ v)
    by_cases hi : i < 32 <;> simp [hi, Array.getElem?_replicate]
  change HKDF.Hash.sha256.hash (pad _ 0x5c ++ HKDF.Hash.sha256.hash (pad _ 0x36 ++ ikm)) =
    HKDF.Hash.sha256.hash (pad _ 0x5c ++ HKDF.Hash.sha256.hash (pad _ 0x36 ++ ikm))
  simp only [show ¬ (RFC5869.defaultSalt .sha256).size > HKDF.Hash.sha256.blockBytes by decide +kernel,
    show ¬ ByteArray.empty.size > HKDF.Hash.sha256.blockBytes by decide +kernel, ite_false, pads]

theorem extractModel (p : Vector (BitVec 64) 4) (suite salt : ByteArray) (label : String)
    (ikm : ByteArray) :
    HKDF.extract .sha256 ((if salt.isEmpty then none else some salt).getD
      (RFC5869.defaultSalt .sha256)) (concatenation (extractInputs p suite label ikm)) =
      Hpke.labeledExtract suite salt label ikm := by
  have joined : concatenation (extractInputs p suite label ikm) =
      "HPKE-v1".toUTF8 ++ suite ++ label.toUTF8 ++ ikm := rfl
  rw [joined]
  unfold Hpke.labeledExtract
  split
  · rename_i empty
    have eq : salt = .empty := by
      apply ByteArray.ext
      exact Array.eq_empty_of_size_eq_zero (beq_iff_eq.mp empty)
    subst salt
    exact defaultSalt_extract _
  · rfl

theorem expandModel (p : Vector (BitVec 64) 5) (suite prk : ByteArray) (label : String)
    (info : ByteArray) (n : Nat) :
    HKDF.expand .sha256 prk (concatenation (expandInputs p suite label info n)) n =
      Hpke.labeledExpand suite prk label info n := by
  unfold Hpke.labeledExpand
  congr 2

end ProvableZdr.Gate.Proof.Crypto
