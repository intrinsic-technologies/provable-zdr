import AesGcm.Proofs.Machine.Fixslice.Representation
import Standards.NIST.AES.Transformations
import Init.Data.UInt.Bitwise

namespace AesGcm.Proofs.Machine.Fixslice

abbrev StandardBlocks := Fin 4 → Standards.NIST.AES.Block

def fromStandard (x : StandardBlocks) : Blocks := fun b j ↦ (x b)[j.val].toBitVec

def toStandard (x : Blocks) : StandardBlocks := fun b ↦
  Vector.ofFn fun j ↦ UInt8.ofBitVec (x b j)

def encodeStandard (x : StandardBlocks) : Planes := encode (fromStandard x)

theorem fromStandard_toStandard (x : Blocks) : fromStandard (toStandard x) = x := by
  funext b j
  simp only [fromStandard, toStandard, Vector.getElem_ofFn]

def xorBlocks (x y : Blocks) : Blocks := fun b j ↦ x b j ^^^ y b j

def xorPlanes (x y : Planes) : Planes := fun p ↦ x p ^^^ y p

theorem encode_xorBlocks (x y : Blocks) :
    encode (xorBlocks x y) = xorPlanes (encode x) (encode y) := by
  funext p
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (encode (xorBlocks x y) p).getLsbD i =
    (encode x p ^^^ encode y p).getLsbD i
  rw [BitVec.getLsbD_xor, getLsbD_encode _ p ⟨i, hi⟩,
    getLsbD_encode x p ⟨i, hi⟩, getLsbD_encode y p ⟨i, hi⟩]
  exact BitVec.getLsbD_xor

def broadcast (x : Fin 16 → BitVec 8) : Blocks := fun _ ↦ x

end AesGcm.Proofs.Machine.Fixslice
