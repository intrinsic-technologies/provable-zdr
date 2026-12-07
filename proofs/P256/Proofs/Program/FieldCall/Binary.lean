import P256.Proofs.Program.FieldCall.Memory

set_option autoImplicit false

namespace P256.Proofs.Program.FieldCall

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Field
open X86 X86.Machine X86.UserProcess X86Proofs

variable {outerEntry : BitVec 64} {outerInput outerOutput outerReserve frameOffset : Nat}

structure BinaryCallSite (outerReserve frameOffset : Nat) (entry : BitVec 64) (reserve : Nat) where
  codeOffset : Nat
  disp : BitVec 32
  codeBound : codeOffset + 5 < 118431
  bytes : Extracted.textBytes.toListFrom codeOffset 5 = encodeCallRel32 disp
  target : branchTarget (Extracted.textAddress + BitVec.ofNat 64 codeOffset) 5 (disp.signExtend 64) = entry
  entryLow : entry.toNat < 2^32
  entryProgram : InProgram entry
  layout : StackCallLayout outerReserve 32 32 reserve
  stack : layout.stackOffset = frameOffset + 8
  outputSaved : 80 ≤ layout.outputOffset
  rightOffset : Nat
  rightAbove : rightOffset + 8 ≤ frameOffset + 8
  rightEnd : 32 ≤ rightOffset + 8
  rightApart : layout.outputOffset + 32 ≤ rightOffset ∨ rightOffset + 32 ≤ layout.outputOffset

variable {inputRegister : Syntax.Reg}

abbrev BinaryContinuation [Bindings] {outerReserve frameOffset : Nat} {entry : BitVec 64} {reserve : Nat}
    (s t : RamState) (boundary : ReturnBoundary) (site : BinaryCallSite outerReserve frameOffset entry reserve)
    (x y : Nat) (op : Nat → Nat → Nat) (atStep : Nat → RamState → Prop) : Prop :=
  ∀ v, Advances boundary 1 t v → stackPtr v = stackPtr s - BitVec.ofNat 64 (frameOffset+8) →
    (returnBoundary v).rip = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset + 5 →
    v.regValue .rsi = stackPtr s - BitVec.ofNat 64 site.layout.inputOffset →
    v.regValue .rdx = stackPtr s - BitVec.ofNat 64 site.rightOffset →
    v.regValue .rdi = stackPtr s - BitVec.ofNat 64 site.layout.outputOffset →
    v.regValue .rcx = t.regValue .rcx → BinaryFieldPre v boundary entry reserve →
    MontgomeryAt v (v.regValue .rsi) x → MontgomeryAt v (v.regValue .rdx) y →
    ∃ count u, Advances boundary count v u ∧ CalleeResult v u boundary 32 reserve ∧
      MontgomeryAt u (v.regValue .rdi) (op x y) ∧ atStep (1+count) u

/-- Transport the selected binary field result and its instruction count through
the measured CALL, including the preserved RCX used by field selection. -/
theorem binary_call_tracked [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {entry : BitVec 64} {reserve x y : Nat} {op : Nat → Nat → Nat}
    (pre : CalleePre s boundary outerEntry outerInput outerOutput outerReserve inputRegister) (state : FrameState s t outerOutput outerReserve (BitVec.ofNat 64 frameOffset))
    (site : BinaryCallSite outerReserve frameOffset entry reserve)
    {atStep : Nat → RamState → Prop} (routine : BinaryContinuation s t boundary site x y op atStep)
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset)
    (input : t.regValue .rsi = stackPtr s - BitVec.ofNat 64 site.layout.inputOffset)
    (right : t.regValue .rdx = stackPtr s - BitVec.ofNat 64 site.rightOffset)
    (output : t.regValue .rdi = stackPtr s - BitVec.ofNat 64 site.layout.outputOffset)
    (hx : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.layout.inputOffset) x)
    (hy : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.rightOffset) y) :
    ∃ fuel u, Advances boundary fuel t u ∧ atStep fuel u ∧ FrameState s u outerOutput outerReserve (BitVec.ofNat 64 frameOffset) ∧
      u.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset + (5 : BitVec 64) ∧
      MontgomeryAt u (stackPtr s - BitVec.ofNat 64 site.layout.outputOffset) (op x y) ∧
      (∀ r ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15], u.regValue r = t.regValue r) ∧
      (∀ offset len : Nat, offset ≤ frameOffset → len ≤ offset + 8 →
        (offset + 32 ≤ site.layout.outputOffset ∨ site.layout.outputOffset + len ≤ offset) →
        ∀ i < len, u.external[stackPtr s - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]? =
          t.external[stackPtr s - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]?) ∧
      MemoryWriteFrame t u #v[workRegion s outerReserve] := by
  have capacity := site.layout.capacity
  have outputAbove := site.layout.outputAbove
  have aligned := site.layout.aligned
  rw [site.stack] at capacity outputAbove aligned
  have saved := site.outputSaved
  have frameBound : frameOffset + 8 ≤ outerReserve := by omega
  have frameSaved : 48 ≤ frameOffset := by omega
  have frameAligned : (frameOffset + 8) % 8 = 0 := by omega
  have bounds := stack_bounds pre.stack
  obtain ⟨v, run, ready, effect⟩ := scalar_call pre frameBound frameAligned state site.codeOffset site.disp
    (Nat.le_of_lt site.codeBound) site.bytes (by rw [site.target]; exact site.entryLow)
    (by rw [site.target]; exact site.entryProgram) rip
  have frame := state.after_call pre frameBound frameSaved ready effect
  have vin : v.regValue .rsi = stackPtr s - BitVec.ofNat 64 site.layout.inputOffset :=
    (effect.agrees.read (n := 64) (r := 6) (by simp)).trans input
  have vright : v.regValue .rdx = stackPtr s - BitVec.ofNat 64 site.rightOffset :=
    (effect.agrees.read (n := 64) (r := 2) (by simp)).trans right
  have vout : v.regValue .rdi = stackPtr s - BitVec.ofNat 64 site.layout.outputOffset :=
    (effect.agrees.read (n := 64) (r := 7) (by simp)).trans output
  have ret : (returnBoundary v).rip = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset + (5 : BitVec 64) := (callEffect_stack effect).1
  have cp : BinaryFieldPre v boundary entry reserve := by
    apply BinaryFieldPre.of_stack pre site.layout site.rightOffset
    · simpa only [site.stack] using site.rightAbove
    · exact site.rightEnd
    · exact site.rightApart
    · exact frame.bindingsSupported
    · exact frame.machine
    · exact frame.directionFlag
    · exact frame.loaded
    · exact frame.allocated
    · exact effect.rip.trans site.target
    · rw [site.stack]
      exact frame.rsp
    · exact vin
    · exact vright
    · exact vout
    · rw [ret]
      rw [show Extracted.textAddress + BitVec.ofNat 64 site.codeOffset + (5 : BitVec 64) =
        Extracted.textAddress + BitVec.ofNat 64 (site.codeOffset+5) by
          rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl]
      exact inProgram_of_textOffset _ site.codeBound
  have hleft := site.layout.inputAbove
  rw [site.stack] at hleft
  have hleftEnd := site.layout.inputEnd
  have vx : MontgomeryAt v (v.regValue .rsi) x := by
    rw [vin]
    exact ⟨hx.1, hx.2.1, fun i hi => (scalar_call_byte (frameOffset := frameOffset) (by omega) state effect (by omega) hleftEnd hi).trans (hx.2.2 i hi)⟩
  have vy : MontgomeryAt v (v.regValue .rdx) y := by
    rw [vright]
    exact ⟨hy.1, hy.2.1, fun i hi => (scalar_call_byte (frameOffset := frameOffset) (by omega) state effect (by have := site.rightAbove; omega)
      site.rightEnd hi).trans (hy.2.2 i hi)⟩
  obtain ⟨fuel,u,run',result,value,tracked⟩ := routine v run frame.rsp ret vin vright vout
    (effect.agrees.read (n := 64) (r := 1) (by simp)) cp vx vy
  have hout := site.layout.outputAbove
  rw [site.stack] at hout
  refine ⟨1+fuel, u, run.trans run', tracked, after_result pre frame result (by omega)
    (stack_result_work_frame pre frame result vout (by omega) site.outputSaved (by omega) frameSaved), result.rip.trans ret, vout ▸ value, ?_, ?_, ?_⟩
  · intro r hr
    apply (result.calleeSaved r hr).trans
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact effect.agrees.read (n := 64) (r := 3) (by simp)
    · exact effect.agrees.read (n := 64) (r := 5) (by simp)
    · exact effect.agrees.read (n := 64) (r := 12) (by simp)
    · exact effect.agrees.read (n := 64) (r := 13) (by simp)
    · exact effect.agrees.read (n := 64) (r := 14) (by simp)
    · exact effect.agrees.read (n := 64) (r := 15) (by simp)
  · intro offset len ho hl apart i hi
    exact (stack_result_byte pre frame result vout frameBound (by omega) ho hl apart hi).trans
      (scalar_call_byte (frameOffset := frameOffset) (by omega) state effect ho hl hi)

  · exact memoryWriteFrame_trans (field_call_work_frame pre state frameBound frameSaved effect)
      (stack_result_work_frame pre frame result vout (by omega) site.outputSaved (by omega) frameSaved)


theorem binary_call [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {entry : BitVec 64} {reserve x y : Nat} {op : Nat → Nat → Nat}
    (pre : CalleePre s boundary outerEntry outerInput outerOutput outerReserve inputRegister) (state : FrameState s t outerOutput outerReserve (BitVec.ofNat 64 frameOffset))
    (site : BinaryCallSite outerReserve frameOffset entry reserve)
    (routine : ∀ (v : RamState), BinaryFieldPre v boundary entry reserve →
      MontgomeryAt v (v.regValue .rsi) x → MontgomeryAt v (v.regValue .rdx) y →
      ∃ u, CalleeResult v u boundary 32 reserve ∧ MontgomeryAt u (v.regValue .rdi) (op x y))
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset)
    (input : t.regValue .rsi = stackPtr s - BitVec.ofNat 64 site.layout.inputOffset)
    (right : t.regValue .rdx = stackPtr s - BitVec.ofNat 64 site.rightOffset)
    (output : t.regValue .rdi = stackPtr s - BitVec.ofNat 64 site.layout.outputOffset)
    (hx : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.layout.inputOffset) x)
    (hy : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.rightOffset) y) :
    ∃ fuel u, Advances boundary fuel t u ∧ FrameState s u outerOutput outerReserve (BitVec.ofNat 64 frameOffset) ∧
      u.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset + (5 : BitVec 64) ∧
      MontgomeryAt u (stackPtr s - BitVec.ofNat 64 site.layout.outputOffset) (op x y) ∧
      (∀ r ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15], u.regValue r = t.regValue r) ∧
      (∀ offset len : Nat, offset ≤ frameOffset → len ≤ offset + 8 →
        (offset + 32 ≤ site.layout.outputOffset ∨ site.layout.outputOffset + len ≤ offset) →
        ∀ i < len, u.external[stackPtr s - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]? =
          t.external[stackPtr s - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]?) ∧
      MemoryWriteFrame t u #v[workRegion s outerReserve] := by
  obtain ⟨fuel,u,steps,_,post⟩ := binary_call_tracked (atStep := fun _ _ => True) pre state site
    (fun v _ _ _ _ _ _ _ valid left right => by
      obtain ⟨u,result,value⟩ := routine v valid left right
      obtain ⟨count,steps⟩ := result.execution
      exact ⟨count,u,steps,result,value,trivial⟩) rip input right output hx hy
  exact ⟨fuel,u,steps,post⟩

end P256.Proofs.Program.FieldCall
