import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Info.Compression
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandFilled
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandResidual

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common Common.Machine NewExpand NewExpand.Expand Spec Spec.Gate
attribute [local instance] bodyBindings

/-- Pair a descriptor that fills at least one SHA block, with either an empty or a partial input buffer. -/
theorem longSlice {e : Edge} {h ret state initial args tick entry s}
    (v : EntryView e.after initial) (facts : CallFacts .expand args v h ret state) (base : Covered v tick s)
    (stack : stackPtr s = stackPtr initial-920)
    {key info previous : ByteArray} {ptr : BitVec 64} {length : Nat}
    {cursorAddress : BitVec 64}
    (pre : SlicePre entry (returnBoundary initial) key info ptr cursorAddress length) (positive : 0 < length) (limit : length ≤ 8160)
    (saved : SavedFrame entry s (returnBoundary initial) length) (hmac : HmacAt s (stackPtr s + 272) key previous)
    (pc : s.RIP = if previous.size % 64 = 0 then 0x2000f7f5 else 0x2000f74b)
    (src : s.regValue .rbx = ptr) (len : s.regValue .rbp = BitVec.ofNat 64 info.size)
    (index : s.regValue .r14 = BitVec.ofNat 64 (previous.size % 64))
    (room : s.regValue .rdx = BitVec.ofNat 64 (64 - previous.size % 64))
    (remaining : s.regValue .r15 = BitVec.ofNat 64 (info.size - (64 - previous.size % 64)))
    (fits : 64 - previous.size % 64 ≤ info.size) (memcpy : s.regValue .r12 = 0x2000dd60)
    (watch : ∀ j < info.size, v.watch (ptr+BitVec.ofNat 64 j)) :
    ∃ t, SavedFrame entry t (returnBoundary initial) length ∧ (∃ fuel, Advances (returnBoundary initial) fuel s t) ∧
      t.RIP = 0x2000f7de ∧ t.regValue .r12 = s.regValue .r12 ∧ t.regValue .r13 = s.regValue .r13 ∧
      MemoryWriteFrame s t (Info.longRegions s) ∧ HmacAt t (stackPtr t + 272) key (previous ++ info) ∧ ∃ j, Covered v j t := by
  apply Info.longInputWith (fun t => ∃ j, CountCovered v j t) (fun t => ∃ j, Covered v j t)
    pre positive limit saved hmac pc src len index room remaining fits memcpy
  · intro u ip four
    exact ⟨_,alignedBlockCount v facts base ip four⟩
  · intro ip
    exact fillSlice v facts base stack pre positive limit saved ip hmac src index room remaining fits memcpy watch
  · rintro off message u ⟨j,atU⟩ sv active aligned within ip source size count target
    exact bulkSlice v facts atU (sv.sp.trans (saved.sp.symm.trans stack)) pre positive limit sv active aligned
      within ip source size count target watch

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
