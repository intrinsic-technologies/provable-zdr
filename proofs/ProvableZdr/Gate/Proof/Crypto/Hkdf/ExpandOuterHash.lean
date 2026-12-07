import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Finalize.Outer
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandSerialize
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandOuterPad
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandFinalBlock

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Proofs.Program Hkdf.Spec.Program Common.CallFrame Common.Machine Common.SHA256 NewExpand NewExpand.Expand Finalize Spec Spec.Gate
attribute [local instance] bodyBindings

/-- Serialize the inner digest, pad and compress the outer block, and serialize the expansion output. -/
theorem finishOuter {e : Edge} {h ret state initial args entry s tick}
    {key : ByteArray} {length : Nat} {innerHash outerHash : Array UInt32}
    (v : EntryView e.after initial) (facts : CallFacts .expand args v h ret state)
    (atS : Covered v tick s) (caller : stackPtr entry = stackPtr initial-384)
    (pre : BodyPre entry (returnBoundary initial) key length) (pos : 0 < length) (bound : length ≤ 8160)
    (saved : SavedFrame entry s (returnBoundary initial) length) (pc : s.RIP = 0x2000f3bd)
    (r13 : s.regValue .r13 = stackPtr s + 16) (r15 : s.regValue .r15 = stackPtr s + 144)
    (inner : HashStateAt s (stackPtr s + 144) innerHash)
    (outer : HashStateAt s (stackPtr s + 184) outerHash)
    (count : loadBytes s.external (stackPtr s + 216) 8 = .ok 1) :
    ∃ fuel t, Advances (returnBoundary initial) fuel s t ∧ SavedFrame entry t (returnBoundary initial) length ∧
      t.RIP = 0x2000f53c ∧ stackPtr t = stackPtr s ∧ PreservesABI s t ∧
      MemoryWriteFrame s t (Outer.writeRegions (stackPtr s)) ∧
      (⟨(stackPtr t + 16).toNat, 32⟩ : MemoryRegion).HasBytes t.external
        (Outer.digest innerHash outerHash) ∧ ∃ j, Covered v j t := by
  apply Outer.finalizeOuterWith (fun t => ∃ j, Covered v j t) pre pos bound saved pc r13 r15 inner outer count ⟨_,atS⟩
  · rintro u hash saved phase ip words ⟨j,atU⟩
    have stack : stackPtr u = stackPtr initial-920 := by
      rw [show stackPtr u = stackPtr entry-536 from saved.sp,caller,BitVec.sub_sub]; rfl
    obtain ⟨t,run,sv,rip,sp,agree,bytes,atT⟩ := serialize v facts atU stack pre pos bound saved phase ip words
    exact ⟨24,t,run,sv,rip,sp,agree,bytes,_,atT⟩
  · rintro u hash digest saved ip r15 ct bytes words ⟨j,atU⟩
    have stack : stackPtr u = stackPtr initial-920 := by
      rw [show stackPtr u = stackPtr entry-536 from saved.sp,caller,BitVec.sub_sub]; rfl
    obtain ⟨t,run,sv,rip,sp,abi,frame,out,eighth,hashT,atT⟩ := outerPadding v facts atU stack pre pos bound saved
      ip r15 ct bytes words
    exact ⟨10,t,run,sv,rip,sp,abi,frame,out,eighth,hashT,_,atT⟩
  · rintro u block hash saved ip r13 bytes eighth words ⟨j,atU⟩
    apply Outer.compressOuterWith (fun t => ∃ j, Covered v j t) pre pos bound saved ip r13 bytes eighth words
    intro avoids
    exact finalBlock v facts atU caller pre saved.toRunning (by simp) avoids saved.sp .outer ip (fun _ => r13)
      bytes eighth words

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
