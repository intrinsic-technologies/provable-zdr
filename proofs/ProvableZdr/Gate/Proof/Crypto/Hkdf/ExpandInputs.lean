import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandSlice
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandInfoWatch
import Hkdf.Proofs.ExpandFromPrk.BodyPre

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common Common.Machine NewExpand NewExpand.Expand Spec Spec.Gate
attribute [local instance] bodyBindings

/-- Fold the physical descriptor-loop proof over the five Rust slices of a gate expand call. -/
theorem absorbInputs {e : Edge} {h ret state initial args c s tick previous} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state) (core : ExpandFromPrk.ReadyBody initial c args.prk)
    (p : Vector (BitVec 64) 5) :
    let inputs := expandInputs p args.suite args.label args.info args.length
    ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes initial args.prk inputs args.length →
    ArrayPre c (returnBoundary initial) args.prk inputs args.length → 0 < args.length → args.length ≤ 8160 →
    SavedFrame c s (returnBoundary initial) args.length → s.RIP = 0x2000f6c3 → Covered v tick s →
    slot s 248 = c.regValue .rdx → slot s 232 = c.regValue .rsi →
    slot s 440 = c.regValue .rsi + BitVec.ofNat 64 (16 * inputs.size) →
    s.regValue .r12 = 0x2000dd60 → HmacAt s (stackPtr s + 272) args.prk previous →
    ∃ fuel t, Advances (returnBoundary initial) fuel s t ∧ SavedFrame c t (returnBoundary initial) args.length ∧
      t.RIP = 0x2000f8a0 ∧ HmacAt t (stackPtr t + 272) args.prk (previous ++ concatenation inputs) ∧
      t.regValue .r12 = s.regValue .r12 ∧ slot t 432 = s.regValue .r15 ∧
      MemoryWriteFrame s t (Info.regions (stackPtr s)) ∧ ∃ j, Covered v j t := by
  intro inputs valid pre pos limit saved ip paired count table stop copy hash
  have sp : stackPtr s = stackPtr initial-920 := by
    rw [show stackPtr s = stackPtr c-536 from saved.sp,core.rsp,BitVec.sub_sub]; rfl
  have watches := inputWatch v facts valid
  apply Info.absorbArrayWith (fun t => ∃ j, Covered v j t) pre pos limit saved ip count table stop copy hash
  · intro t run middle
    have size : inputs.size = 5 := rfl
    have nonzero : slot s 248 ≠ 0 := by
      intro zero
      have len := pre.count
      rw [← count,zero,size] at len
      contradiction
    exact ⟨_,descriptorHead v facts paired ip sp (by simpa only [if_neg nonzero] using run)
      (by simpa only [if_neg nonzero] using middle)⟩
  · intro i
    have record : ∀ j < 16, v.watch ((c.regValue .rsi + BitVec.ofNat 64 (16*i.val)) + BitVec.ofNat 64 j) := by
      intro j hj
      have read := (watches i).1 j hj
      simpa only [core.table,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] using read
    intro t previous preSlice posSlice limitSlice savedSlice ipSlice addressSlice copySlice hashSlice coveredSlice
    exact sliceRun (key := args.prk) (length := args.length) (info := inputs[i].bytes)
      v facts core.rsp record (watches i).2 preSlice posSlice limitSlice savedSlice
      ipSlice addressSlice copySlice hashSlice coveredSlice

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
