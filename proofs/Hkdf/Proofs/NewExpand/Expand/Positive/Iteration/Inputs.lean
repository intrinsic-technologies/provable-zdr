import Hkdf.Proofs.NewExpand.Expand.Frame

namespace Hkdf.Proofs.NewExpand.Expand

open Hkdf.Spec.Program Hkdf.Proofs.Common
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem roundHmac [Bindings] {entry s : RamState} {boundary : ReturnBoundary}
    {key : ByteArray} {length : Nat} (pre : BodyPre entry boundary key length)
    (frame : MemoryWriteFrame entry s
      #v[registerRegion entry .rcx (writtenLength length), Stack.region entry 2264])
    (pos : 0 < length) (bound : length ≤ 8160) : HmacAt s (entry.regValue .rdi) key ByteArray.empty := by
  apply pre.hmac.of_copy
  simp only [writtenLength, bound, ↓reduceIte] at frame
  apply CallFrame.frame_agrees_of_disjoint frame
  · have bounded := pre.call.readsBounded (registerRegion entry .rdi 144) (by simp)
    change (entry.regValue .rdi).toNat + 144 < 2^32 at bounded
    omega
  · exact fun w hw => ((pre.separation pos bound).2 w hw).1 (registerRegion entry .rdi 144) (by simp)

theorem roundInputs [Bindings] {entry s : RamState} {boundary : ReturnBoundary}
    {key info : ByteArray} {ptr address : BitVec 64} {length : Nat}
    (pre : SlicePre entry boundary key info ptr address length)
    (frame : MemoryWriteFrame entry s
      #v[registerRegion entry .rcx (writtenLength length), Stack.region entry 2264])
    (pos : 0 < length) (bound : length ≤ 8160) :
    HmacAt s (entry.regValue .rdi) key ByteArray.empty ∧
      memLoad s.external address 64 = ptr ∧
      memLoad s.external (address + 8) 64 = BitVec.ofNat 64 info.size ∧
      ValidInput s.external ⟨ptr.toNat, info.size⟩ info := by
  have hmac := roundHmac pre.toBodyPre frame pos bound
  simp only [writtenLength, bound, ↓reduceIte] at frame
  have sep := pre.sliceSeparation pos bound
  have apart {region : MemoryRegion} (member : region ∈
        [⟨address.toNat, 16⟩, ⟨ptr.toNat, info.size⟩]) :
      ∀ written ∈ #v[registerRegion entry .rcx length, Stack.region entry 2264],
        region.Disjoint written := fun written hw ↦ (sep.2 written hw).1 region member
  have descriptor : (Component.mem address 16).Agrees entry s := by
    apply CallFrame.frame_agrees_of_disjoint frame
    · have bounded : address.toNat + 16 < 2^32 := pre.tableBound
      omega
    · exact apart (by simp)
  have pointer : memLoad entry.external address 64 = ptr := by
    apply Memory.memLoad_of_loadBytes64
    simpa only [registerRegion, BitVec.ofNat_toNat, BitVec.setWidth_eq] using pre.pointerWord.2
  have count : memLoad entry.external (address + 8) 64 = BitVec.ofNat 64 info.size := by
    apply Memory.memLoad_of_loadBytes64
    simpa only [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.ofNat_eq_ofNat] using pre.lengthWord.2
  have valid := pre.infoBytes pos bound
  refine ⟨hmac, ?_, ?_, valid.1, CallFrame.frame_hasBytes frame (apart (by simp)) ?_ valid.2⟩
  · simpa only [BitVec.add_zero, BitVec.ofNat_eq_ofNat] using
      (CallFrame.agrees_memLoad_offset (offset := 0) (width := 64) descriptor (by decide)).trans
        (by simpa only [BitVec.add_zero, BitVec.ofNat_eq_ofNat] using pointer)
  · exact (CallFrame.agrees_memLoad_offset (offset := 8) descriptor (by decide)).trans count
  · have h := valid.1
    change ptr.toNat + info.size < 2^32 at h
    change ptr.toNat + info.size ≤ 2^64
    omega

end Hkdf.Proofs.NewExpand.Expand
