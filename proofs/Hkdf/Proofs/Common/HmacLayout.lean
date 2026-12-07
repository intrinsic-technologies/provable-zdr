import Hkdf.Proofs.Common.Memory.LoadBytes
import Hkdf.Proofs.Common.State

namespace Hkdf.Proofs.Common
open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common.SHA256

theorem hmac_of_chaining_bytes {s t : RamState} {p context : BitVec 64} {key : ByteArray}
    (inner : HashStateAt s p (compressBlocks initialHash (HMAC.xorPad (HMAC.keyBlock key) 0x36)))
    (innerCount : loadBytes s.external (p + 32) 8 = .ok 1)
    (outer : HashStateAt s (p + 40) (compressBlocks initialHash (HMAC.xorPad (HMAC.keyBlock key) 0x5c)))
    (outerCount : loadBytes s.external (p + 72) 8 = .ok 1)
    (copied : ∀ i < 80, t.external[context + 64 + BitVec.ofNat 64 i]? =
      s.external[p + BitVec.ofNat 64 i]?)
    (tailLength : t.external[context + 63]? = some 0) : HmacAt t (context) key ByteArray.empty := by
  have subrange (offset : Nat) (i : Nat) (bound : offset + i < 80) :
      t.external[(context + 64 + BitVec.ofNat 64 offset) + BitVec.ofNat 64 i]? =
      s.external[(p + BitVec.ofNat 64 offset) + BitVec.ofNat 64 i]? := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using copied (offset + i) bound
  have count (offset : Nat) (bound : offset + 8 ≤ 80)
      (input : loadBytes s.external (p + BitVec.ofNat 64 offset) 8 = .ok 1) :
      loadBytes t.external (context + 64 + BitVec.ofNat 64 offset) 8 = .ok 1 := by
    apply Bytes.loadBytes64
    intro i hi
    exact (subrange offset i (by omega)).trans (Memory.bytes_of_loadBytes64 input i hi)
  refine ⟨?_, ?_, ?_⟩
  · rw [show HMAC.xorPad (HMAC.keyBlock key) 0x36 ++ ByteArray.empty =
        HMAC.xorPad (HMAC.keyBlock key) 0x36 by simp]
    apply (StreamAt.single_block_iff (HMAC.xorPad_keyBlock_size key 0x36)).mpr
    refine ⟨?_, ?_, ?_⟩
    · rw [← compressBlocks_single _ _ (HMAC.xorPad_keyBlock_size key 0x36)]
      apply hashState_of_bytes inner
      intro i hi
      exact copied i (by omega)
    · exact tailLength
    · simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd] using
        count 32 (by decide) innerCount
  · apply hashState_of_bytes outer
    intro i hi
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd] using
      subrange 40 i (by omega)
  · simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd] using
      count 72 (by decide) outerCount

end Hkdf.Proofs.Common
