import Hkdf.Proofs.Common.State
import Hkdf.Proofs.Wrapper.Absorb.Memory

set_option autoImplicit false

namespace Hkdf.Proofs.NewExpand.Expand.Info.Short

open Prelude X86 X86.Machine X86Proofs
open Hkdf.Proofs.Common Hkdf.Proofs.Common.SHA256

theorem hmac_append_buffered {s t : RamState} {p : BitVec 64} {key prev info : ByteArray}
    (input : HmacAt s p key prev) (short : (prev.size % 64) + info.size < 64)
    (keptPrefix : ∀ i < (prev.size % 64),
      t.external[p + BitVec.ofNat 64 i]? = s.external[p + BitVec.ofNat 64 i]?)
    (fields : ∀ i, 64 ≤ i → i < 144 →
      t.external[p + BitVec.ofNat 64 i]? = s.external[p + BitVec.ofNat 64 i]?)
    (copied : (⟨(p + BitVec.ofNat 64 (prev.size % 64)).toNat, info.size⟩ : MemoryRegion).HasBytes
      t.external info)
    (index : t.external[p + 63]? = some (UInt8.ofNat ((prev.size % 64) + info.size))) :
    HmacAt t p key (prev ++ info) := by
  let pad := HMAC.xorPad (HMAC.keyBlock key) 0x36
  have padSize : pad.size = 64 := HMAC.xorPad_keyBlock_size key 0x36
  have count : (pad ++ prev).size % 64 = prev.size % 64 := by
    rw [ByteArray.size_append, padSize]
    omega
  have fits : info.size < 64 - (pad ++ prev).size % 64 := by rw [count]; omega
  have sameHash : compressBlocks Hkdf.Proofs.NIST.SHA256.initialHash (pad ++ (prev ++ info)) =
      compressBlocks Hkdf.Proofs.NIST.SHA256.initialHash (pad ++ prev) := by
    rw [← ByteArray.append_assoc]
    exact Hkdf.Proofs.Wrapper.Absorb.compressBlocks_append_short _ _ _ fits
  have tailSize : (remainderBytes (pad ++ prev)).size = prev.size % 64 :=
    (remainderBytes_size _).trans count
  have front : (⟨p.toNat, (remainderBytes (pad ++ prev)).size⟩ : MemoryRegion).HasBytes t.external
      (remainderBytes (pad ++ prev)) := by
    refine ⟨rfl, fun i => ?_⟩
    have j : i.val < prev.size % 64 := calc
      i.val < (remainderBytes (pad ++ prev)).size := i.isLt
      _ = prev.size % 64 := tailSize
    have byte := input.inner.tail.2 i
    simpa only [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] using
      (keptPrefix i.val j).trans (by
        simpa only [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, pad, remainderBytes] using byte)
  have nextTail := Hkdf.Proofs.Wrapper.Absorb.hasBytes_append front (b := info) (by rwa [tailSize])
  have countNext : (pad ++ (prev ++ info)).size % 64 = prev.size % 64 + info.size := by
    simp only [ByteArray.size_append, padSize]
    omega
  have sameBlocks : (pad ++ (prev ++ info)).size / 64 = (pad ++ prev).size / 64 := by
    simp only [ByteArray.size_append, padSize]
    omega
  have segment (offset count : Nat) (lo : 64 ≤ offset) (hi : offset + count ≤ 144) :
      (Component.mem (p + BitVec.ofNat 64 offset) count).Agrees s t := by
    intro i bound
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact fields _ (by omega) (by omega)
  refine ⟨⟨?_, ?_, ?_, ?_⟩,
    hashState_of_bytes input.outerHash (segment 104 32 (by decide) (by decide)),
    (Memory.loadBytes_congr (segment 136 8 (by decide) (by decide))).trans input.outerBlocks⟩
  · change HashStateAt t (p + 64)
      (compressBlocks Hkdf.Proofs.NIST.SHA256.initialHash (pad ++ (prev ++ info)))
    rw [sameHash]
    exact hashState_of_bytes input.inner.hashWords (segment 64 32 (by decide) (by decide))
  · change (⟨p.toNat, (pad ++ (prev ++ info)).size % 64⟩ : MemoryRegion).HasBytes t.external
      (remainderBytes (pad ++ (prev ++ info)))
    rw [countNext, ← ByteArray.append_assoc, Hkdf.Proofs.Wrapper.Absorb.remainderBytes_append_short _ _ fits]
    simpa only [ByteArray.size_append, tailSize] using nextTail
  · change t.external[p + 63]? = some (UInt8.ofNat ((pad ++ (prev ++ info)).size % 64))
    rw [countNext]
    exact index
  · change loadBytes t.external (p + 96) 8 = .ok (BitVec.ofNat 64 ((pad ++ (prev ++ info)).size / 64))
    rw [sameBlocks]
    exact (Memory.loadBytes_congr (segment 96 8 (by decide) (by decide))).trans input.inner.blocks

end Hkdf.Proofs.NewExpand.Expand.Info.Short
