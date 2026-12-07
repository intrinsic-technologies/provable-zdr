import Hkdf.Proofs.Standard.Extract.Return
import Hkdf.Proofs.Standard.Traced.Epilogue

set_option autoImplicit false

namespace Hkdf.Proofs.Standard.Extract

open Hkdf.Spec.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common Hkdf.Proofs.Standard Hkdf.Proofs.Common.Machine

/-- The output copy, epilogue and RET at exact ticks, with the copy's stores traced. -/
theorem finish_exact [bindings : Bindings]
    {initial s : RamState} {salt : Option ByteArray} {inputs : Array Input}
    {digest : ByteArray} (ctx : Standard.Context initial salt inputs)
    (state : Standard.State initial s) (rip : s.RIP = 0x2000174c)
    (rsp : stackPtr s = Standard.frameBase initial)
    (pointer : memLoad s.external (Standard.frameBase initial + 96) 64 = initial.regValue .r9)
    (bytes : (⟨(Standard.hmacBase initial).toNat,32⟩ : MemoryRegion).HasBytes s.external digest)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode Copy.runRows) :
    ∃ c u t, Advances (returnBoundary initial) 13 s c ∧
      _root_.Crypto.StoreTrace decode (returnBoundary initial) s 13 (_root_.Crypto.WritesByte (Copy.effect s).writes) ∧
      ReadyToStep c ∧ (Copy.effect s).Holds s c ∧ Advances (returnBoundary initial) 7 c u ∧ u.RIP = 0x200017a2 ∧
      stackPtr u = stackPtr initial ∧ stackTop u = (returnBoundary initial).rip ∧ MemReadable u (stackPtr u) 8 ∧
      (stackTop u).toNat < 2^32 ∧ Returns (returnBoundary initial) 1 u t := by
  have outside := (Standard.returnBoundary_valid ctx).2.2
  have ptr : Copy.outputPtr s = initial.regValue .r9 := by
    change memLoad s.external (stackPtr s + 96) 64 = _
    rw [rsp]
    exact pointer
  obtain ⟨copied, copyRun, copyReady, _, copyEffect, copyTrace⟩ :=
    Copy.run_checked (returnBoundary initial) outside decode registered s
      (Hkdf.Proofs.Common.Machine.supportedMachine_readyToStep state.machine)
      (Copy.code state.loaded) (copy_pre ctx state rip rsp pointer)
  have copyFrame := copy_agrees rsp ptr copyEffect
  have copiedSaved := copy_saved ctx state copyFrame
  have copiedRsp : rspOf copied = frameBase initial :=
    (copyFrame.read (n := 64) (r := 4) (by simp [copyComponents])).trans rsp
  have copiedWriteFrame := copy_writeFrame ctx copyFrame
  have copiedLoaded := Common.Machine.programLoaded_of_separation copiedWriteFrame
    state.loaded ctx.call.outputSeparation
  have readable (offset : Nat) (bound : offset ≤ 1792) :
      MemReadable copied (stackPtr initial - BitVec.ofNat 64 offset) 8 := by
    have original := Standard.stack_readable ctx state (len := 8) bound (by omega)
    exact ⟨original.low, fun i hi ↦ copyFrame.grow _ (original.mem i hi)⟩
  have pre : Epilogue.Pre copied := by
    refine ⟨copyEffect.rip, ?_⟩
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · simpa only [copiedRsp, frameBase, Hkdf.Proofs.Common.Machine.stackPtr_eq_regValue_rsp,
        Nat.reduceMul, Nat.reduceAdd,
        BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.ofNat_eq_ofNat,
        BitVec.reduceNeg, BitVec.reduceAdd] using readable 48 (by decide)
    · simpa only [copiedRsp, frameBase, Hkdf.Proofs.Common.Machine.stackPtr_eq_regValue_rsp,
        Nat.reduceMul, Nat.reduceAdd,
        BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.ofNat_eq_ofNat,
        BitVec.reduceNeg, BitVec.reduceAdd] using readable 40 (by decide)
    · simpa only [copiedRsp, frameBase, Hkdf.Proofs.Common.Machine.stackPtr_eq_regValue_rsp,
        Nat.reduceMul, Nat.reduceAdd,
        BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.ofNat_eq_ofNat,
        BitVec.reduceNeg, BitVec.reduceAdd] using readable 32 (by decide)
    · simpa only [copiedRsp, frameBase, Hkdf.Proofs.Common.Machine.stackPtr_eq_regValue_rsp,
        Nat.reduceMul, Nat.reduceAdd,
        BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.ofNat_eq_ofNat,
        BitVec.reduceNeg, BitVec.reduceAdd] using readable 24 (by decide)
    · simpa only [copiedRsp, frameBase, Hkdf.Proofs.Common.Machine.stackPtr_eq_regValue_rsp,
        Nat.reduceMul, Nat.reduceAdd,
        BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.ofNat_eq_ofNat,
        BitVec.reduceNeg, BitVec.reduceAdd] using readable 16 (by decide)
    · simpa only [copiedRsp, frameBase, Hkdf.Proofs.Common.Machine.stackPtr_eq_regValue_rsp,
        Nat.reduceMul, Nat.reduceAdd,
        BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.ofNat_eq_ofNat,
        BitVec.reduceNeg, BitVec.reduceAdd] using readable 8 (by decide)
  obtain ⟨returned, epilogueRun, epilogueReady, _, epilogueEffect, _⟩ :=
    Epilogue.Traced.run_checked (returnBoundary initial) outside _
      (_root_.Crypto.BlockRow.ignore Epilogue.Traced.epilogueRows).checked copied copyReady
      (Epilogue.code copiedLoaded) pre
  have epilogueNoMem : ∀ c ∈ (Epilogue.effect copied).components, ∀ a, ¬ c.Covers a := by
    simp [Epilogue.effect, Effect.components, Component.Covers]
  have epilogueMemory : returned.external = copied.external :=
    epilogueEffect.agrees.external epilogueNoMem
  have returnedRsp : stackPtr returned = stackPtr initial := by
    have word : stackPtr returned = rspOf copied + 520 := epilogueEffect.writes.1
    rw [word, copiedRsp, frameBase]
    exact BitVec.sub_add_cancel _ _
  have top : stackTop returned = (returnBoundary initial).rip := by
    change memLoad returned.external (stackPtr returned) 64 = _
    rw [returnedRsp, epilogueMemory]
    exact copiedSaved.returnAddress
  have returnedRead : MemReadable returned (stackPtr returned) 8 := by
    rw [returnedRsp]
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero] using
      (readable 0 (by decide)).of_external_eq epilogueMemory
  have returnedLoaded : ProgramLoaded returned := by
    intro a b hb
    rw [epilogueMemory]
    exact copiedLoaded a b hb
  obtain ⟨final, step, finalReady, ret⟩ := (ret_effect_step 0x200017a2) returned epilogueReady
    (programText_slice (programLoaded_codeIn returnedLoaded) 0x17a2 [0xc3]
      (by decide) (by decide +kernel))
    ⟨⟨epilogueEffect.rip, returnedRead⟩, top ▸ (Standard.returnBoundary_valid ctx).2.1⟩
  have finalRsp : stackPtr final = (returnBoundary initial).rsp := by
    have word : stackPtr final = stackPtr returned + 8 := ret.writes
    rw [word, returnedRsp]
    rfl
  have finalRip : final.RIP = (returnBoundary initial).rip := ret.rip.trans top
  have returnRun := Returns.of_step step finalRip finalRsp
  have finalMemory : final.external = copied.external :=
    (ret.agrees.external (by simp [Component.Covers])).trans epilogueMemory
  have agrees := (copyFrame.trans epilogueEffect.agrees).trans ret.agrees
  have restoredSaved := restored copiedSaved copiedRsp epilogueEffect
  have saved : CalleeSavedRegistersUnchanged initial final := by
    intro register member
    have previous := restoredSaved register member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (ret.agrees.read (n := 64) (r := 3) (by simp)).trans previous
    · exact (ret.agrees.read (n := 64) (r := 5) (by simp)).trans previous
    · exact (ret.agrees.read (n := 64) (r := 12) (by simp)).trans previous
    · exact (ret.agrees.read (n := 64) (r := 13) (by simp)).trans previous
    · exact (ret.agrees.read (n := 64) (r := 14) (by simp)).trans previous
    · exact (ret.agrees.read (n := 64) (r := 15) (by simp)).trans previous
  exact ⟨copied, returned, final, copyRun, copyTrace, copyReady, copyEffect, epilogueRun, epilogueEffect.rip,
    returnedRsp, top, returnedRead, by rw [top]; exact (Standard.returnBoundary_valid ctx).2.1, returnRun⟩

end Hkdf.Proofs.Standard.Extract
