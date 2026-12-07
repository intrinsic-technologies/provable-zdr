import Hkdf.Proofs.Common.State
import Hkdf.Proofs.ExpandFromPrk.SaveRegisters
import Hkdf.Proofs.Common.CallFrame.Slots
import Hkdf.Proofs.Common.SHA256.Interfaces

set_option autoImplicit false

namespace Hkdf.Proofs.ExpandFromPrk

open Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common
open Hkdf.Proofs.Common.CallFrame Hkdf.Proofs.Common.Machine Hkdf.Proofs.Common.SHA256
open Hkdf.Proofs.Common.StackSlots
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

def hashOffset (outer : Bool) : Nat := if outer then 328 else 368

private def callPc (outer : Bool) : BitVec 64 := if outer then 0x20001349 else 0x200012e5

private def displacement (outer : Bool) : BitVec 32 :=
  if outer then 0x8272 else 0x82d6

private def returnPc (outer : Bool) : BitVec 64 :=
  if outer then 0x2000134e else 0x200012ea

private def layout (outer : Bool) : StackCallLayout 2648 64 32 336 :=
  ⟨384, 192, hashOffset outer, by decide, by decide, by decide,
    by cases outer <;> decide, by decide, by cases outer <;> decide,
    by cases outer <;> decide⟩

abbrev compressionRegions (initial : RamState) (outer : Bool) : Vector MemoryRegion 2 :=
  #v[slotRegion initial (hashOffset outer) 32, slotRegion initial 720 344]

private theorem compression_stack {initial c : RamState}
    (stack : Stack.Valid initial 2648) (rsp : stackPtr c = slot initial 384) :
    Stack.region c 336 = slotRegion initial 720 344 := by
  change (⟨(stackPtr c).toNat - 336,
    (stackPtr c).toNat + 8 - ((stackPtr c).toNat - 336)⟩ : MemoryRegion) = _
  rw [rsp, CallFrame.stack_sub_toNat stack (show 384 ≤ 2648 by decide)]
  change (⟨(stackPtr initial).toNat - 384 - 336,
    (stackPtr initial).toNat - 384 + 8 - ((stackPtr initial).toNat - 384 - 336)⟩
    : MemoryRegion) = ⟨(slot initial 720).toNat, 344⟩
  rw [CallFrame.stack_sub_toNat stack (show 720 ≤ 2648 by decide)]
  have bounds := CallFrame.stack_bounds stack
  have start : (stackPtr initial).toNat - 384 - 336 = (stackPtr initial).toNat - 720 := by omega
  have size : (stackPtr initial).toNat - 384 + 8 - ((stackPtr initial).toNat - 384 - 336) = 344 := by omega
  rw [size, start]

/-- Both one-block calls share the same SHA-256 contract. The stack placement
of the digest words and the call/return PCs distinguish the two calls. -/
theorem compressPadForResult [bindings : Bindings] (outer : Bool) {initial s : RamState} {block : ByteArray}
    (stack : Stack.Valid initial 2648)
    (avoid : (Stack.region initial 2648).Avoids (fun a => InProgram a ∨ InPageTables a))
    (outside : ¬ InProgram (returnBoundary initial).rip) (stride : UnitStringStride bindings)
    (state : Running initial s) (rsp : stackPtr s = slot initial 376)
    (rip : s.RIP = if outer then 0x20001349 else 0x200012e5)
    (destination : s.regValue .rdi = slot initial (hashOffset outer))
    (source : s.regValue .rsi = slot initial 192)
    (count : s.regValue .rdx = 1)
    (words : HashStateAt s (slot initial (hashOffset outer)) initialHash)
    (bytes : (slotRegion initial 192 64).HasBytes s.external block) :
    ∃ c, MemWritable s (pushAddr s) 8 ∧ Advances (returnBoundary initial) 1 s c ∧
      stackPtr c = slot initial 384 ∧ c.regValue .rdi = slot initial (hashOffset outer) ∧
      c.regValue .rsi = slot initial 192 ∧ (returnBoundary c).rip = returnPc outer ∧
      CompressionPre c (returnBoundary initial) initialHash block 1 ∧
      ∀ {t}, CompressionResult c t (returnBoundary initial) initialHash block → Running initial t ∧ stackPtr t = stackPtr s ∧ t.RIP = (if outer then 0x2000134e else 0x200012ea) ∧
      PreservesABI s t ∧ MemoryWriteFrame s t (compressionRegions initial outer) ∧
      HashStateAt t (slot initial (hashOffset outer)) (compressBlocks initialHash block) := by
  have pushAddress : pushAddr s = slot initial 384 := by
    change stackPtr s - 8 = _
    rw [rsp]
    unfold slot
    rw [BitVec.sub_sub]
    rfl
  have instruction : CodeIn (codeRange (callPc outer) (encodeCallRel32 (displacement outer))) s := by
    cases outer
    · exact programText_slice (programLoaded_codeIn state.loaded) 0x12e5 _
        (by decide) (by decide +kernel)
    · exact programText_slice (programLoaded_codeIn state.loaded) 0x1349 _
        (by decide) (by decide +kernel)
  have conditions : PushPre (callPc outer) 5 s := by
    refine ⟨rip, ?_, ?_⟩
    · rw [pushAddress]
      exact stack_writable8 stack avoid state.allocated (by decide) (by decide)
    · rw [pushAddress]
      cases outer
      · exact stack_codeApart stack (fun a ha hp ↦ avoid a ha (.inl hp))
          (offset := 384) (codeOffset := 0x12e5) (by decide) (by decide) (by decide)
      · exact stack_codeApart stack (fun a ha hp ↦ avoid a ha (.inl hp))
          (offset := 384) (codeOffset := 0x1349) (by decide) (by decide) (by decide)
  have step : StepEffect (PushPre (callPc outer) 5)
      (codeRange (callPc outer) (encodeCallRel32 (displacement outer)))
      (callEffect (fun _ ↦ 0x200095c0) (returnPc outer)) := by
    cases outer
    · exact call_rel32_effect_step 0x200012e5 0x82d6 (by decide +kernel)
    · exact call_rel32_effect_step 0x20001349 0x8272 (by decide +kernel)
  have writes : WritesWithin (callEffect (fun _ ↦ 0x200095c0) (returnPc outer) s).components
      #v[Stack.region initial 2648] := by
    intro c hc a ha
    simp only [callEffect, pushEffect_components, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ha.elim
    · rw [pushAddress] at ha
      exact slot_writesWithin stack (by decide) (by decide) ha
    · exact ha.elim
  obtain ⟨c, one, runningC, called, ret⟩ := state.call_exact step instruction conditions
    (boundary_ne_program outside (inProgram_of_textOffset 0x95c0 (by decide))) writes
    (stack_avoids avoid)
  have rspC : stackPtr c = slot initial 384 := called.writes.1.trans pushAddress
  have destinationC : c.regValue .rdi = slot initial (hashOffset outer) :=
    (called.agrees.read (n := 64) (r := 7) (by simp [callEffect, pushEffect_components])).trans destination
  have sourceC : c.regValue .rsi = slot initial 192 :=
    (called.agrees.read (n := 64) (r := 6) (by simp [callEffect, pushEffect_components])).trans source
  have countC : c.regValue .rdx = 1 :=
    (called.agrees.read (n := 64) (r := 2) (by simp [callEffect, pushEffect_components])).trans count
  have callee : CalleePre c (returnBoundary initial) 0x200095c0 64 32 336 := by
    apply callee_pre_of_stack stride stack avoid outside runningC.machine
      runningC.directionFlag runningC.loaded runningC.allocated (layout outer)
      called.rip rspC sourceC destinationC
    rw [ret]
    cases outer
    · exact inProgram_of_textOffset 0x12ea (by decide)
    · exact inProgram_of_textOffset 0x134e (by decide)
  have stackRegion := compression_stack stack rspC
  have pushed : MemoryWriteFrame s c #v[slotRegion initial 720 344] := by
    rw [← stackRegion]
    exact call_frame callee.stack called
  have blockC : (registerRegion c .rsi 64).HasBytes c.external block := by
    rw [registerRegion, sourceC]
    exact frame_hasBytes pushed (by
      intro r hr
      have eq : r = slotRegion initial 720 344 := by simpa only [Vector.mem_singleton] using hr
      rw [eq]
      exact slotRegion_disjoint stack (by decide) (by decide) (.inl (by decide)))
      (slotBound stack (offset := 192) (size := 64) (by decide) (by decide)) bytes
  have hashC : HashStateAt c (c.regValue .rdi) initialHash := by
    rw [destinationC]
    exact hashState_of_bytes words (slot_agrees stack pushed
      (by cases outer <;> decide) (by cases outer <;> decide) (by
      intro r hr
      have eq : r = slotRegion initial 720 344 := by simpa only [Vector.mem_singleton] using hr
      rw [eq]
      exact slotRegion_disjoint stack (by cases outer <;> decide) (by decide)
        (.inl (by cases outer <;> decide))))
  have aligned : (c.regValue .rdi).toNat % 4 = 0 := by
    rw [destinationC, CallFrame.stack_sub_toNat stack (by cases outer <;> decide)]
    have alignment : (stackPtr initial).toNat % 16 = 8 := stack.2.2.2
    have bounds := CallFrame.stack_bounds stack
    cases outer <;> simp only [hashOffset, Bool.false_eq_true, ite_false, ite_true] <;> omega
  have compPre : CompressionPre c (returnBoundary initial) initialHash block 1 :=
    ⟨callee, aligned, countC, blockC, hashC⟩
  refine ⟨c,conditions.write,one,rspC,destinationC,sourceC,congrArg ReturnBoundary.rip ret,compPre,?_⟩
  intro t result
  have contained := stack_layout_within stack (layout outer) rspC destinationC
  have runningT := runningC.of_callee result.toCalleeResult (by
    intro r hr a ha
    exact ⟨Stack.region initial hkdfSha256ExpandMinStackBytes, Vector.mem_singleton_self _, contained r hr a ha⟩)
  obtain ⟨memory, abi⟩ := call_result callee called result.toCalleeResult state.directionFlag
  have footprint : MemoryWriteFrame s t (compressionRegions initial outer) := by
    simpa only [registerRegion, destinationC, stackRegion] using memory
  have rspT : stackPtr t = stackPtr s := result.rsp.trans (congrArg ReturnBoundary.rsp ret)
  refine ⟨runningT, rspT, ?_, abi, footprint, ?_⟩
  · rw [result.rip, ret]
    cases outer <;> rfl
  · simpa only [destinationC] using result.hashWords

theorem compressPad [bindings : Bindings] (outer : Bool) {initial s : RamState} {block : ByteArray}
    (stack : Stack.Valid initial 2648)
    (avoid : (Stack.region initial 2648).Avoids (fun a => InProgram a ∨ InPageTables a))
    (outside : ¬ InProgram (returnBoundary initial).rip) (stride : UnitStringStride bindings)
    (compressOne : ∀ {u : RamState}, CompressionPre u (returnBoundary initial) initialHash block 1 →
      ∃ t, CompressionResult u t (returnBoundary initial) initialHash block)
    (state : Running initial s) (rsp : stackPtr s = slot initial 376)
    (rip : s.RIP = if outer then 0x20001349 else 0x200012e5)
    (destination : s.regValue .rdi = slot initial (hashOffset outer))
    (source : s.regValue .rsi = slot initial 192)
    (count : s.regValue .rdx = 1)
    (words : HashStateAt s (slot initial (hashOffset outer)) initialHash)
    (bytes : (slotRegion initial 192 64).HasBytes s.external block) :
    ∃ t, Running initial t ∧ stackPtr t = stackPtr s ∧ t.RIP = (if outer then 0x2000134e else 0x200012ea) ∧
      PreservesABI s t ∧ MemoryWriteFrame s t (compressionRegions initial outer) ∧
      HashStateAt t (slot initial (hashOffset outer)) (compressBlocks initialHash block) := by
  obtain ⟨_,_,_,_,_,_,_,pre,after⟩ := compressPadForResult outer stack avoid outside stride state rsp rip
    destination source count words bytes
  obtain ⟨t,result⟩ := compressOne pre
  exact ⟨t,after result⟩

end Hkdf.Proofs.ExpandFromPrk
