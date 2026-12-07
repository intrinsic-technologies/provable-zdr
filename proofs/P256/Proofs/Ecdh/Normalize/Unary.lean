import P256.Proofs.Program.FieldCall.Unary

set_option autoImplicit false
namespace P256.Proofs.Ecdh.Normalize
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Field P256.Proofs.Program.FieldCall
open X86 X86.Machine X86.UserProcess X86Proofs

/-- Execute a unary field call from the DH frame with the caller's invariant on the chosen return state. -/
theorem unary_tracked [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {entry : BitVec 64} {outputBytes reserve x : Nat} {resultAt : RamState → BitVec 64 → Prop}
    {atStep : Nat → RamState → Prop} (pre : CalleePre s boundary 0x100000 32 32 3464)
    (state : FrameState s t 32 3464 2056)
    (layout : StackCallLayout 3464 32 outputBytes reserve) (layoutStack : layout.stackOffset = 2064)
    (outputSaved : outputBytes + 48 ≤ layout.outputOffset)
    (codeOffset : Nat) (disp : BitVec 32) (codeBound : codeOffset + 5 < 118431)
    (bytes : Extracted.textBytes.toListFrom codeOffset 5 = encodeCallRel32 disp)
    (target : branchTarget (Extracted.textAddress + BitVec.ofNat 64 codeOffset) 5 (disp.signExtend 64) = entry)
    (entryLow : entry.toNat < 2^32) (entryProgram : InProgram entry)
    (routine : ∀ v, Advances boundary 1 t v →
      (callEffect (fun _ => entry) (Extracted.textAddress+BitVec.ofNat 64 codeOffset+5) t).Holds t v →
      stackPtr v = stackPtr s-2064 → v.regValue .rsi = stackPtr s-BitVec.ofNat 64 layout.inputOffset →
      v.regValue .rdi = stackPtr s-BitVec.ofNat 64 layout.outputOffset → CalleePre v boundary entry 32 outputBytes reserve →
      MontgomeryAt v (v.regValue .rsi) x → ∃ n u, Advances boundary n v u ∧ CalleeResult v u boundary outputBytes reserve ∧
        resultAt u (v.regValue .rdi) ∧ atStep (1+n) u)
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 codeOffset)
    (input : t.regValue .rsi = stackPtr s - BitVec.ofNat 64 layout.inputOffset)
    (output : t.regValue .rdi = stackPtr s - BitVec.ofNat 64 layout.outputOffset)
    (hx : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 layout.inputOffset) x) :
    ∃ fuel u, Advances boundary fuel t u ∧ atStep fuel u ∧ FrameState s u 32 3464 2056 ∧
      u.RIP = Extracted.textAddress + BitVec.ofNat 64 codeOffset + (5 : BitVec 64) ∧
      resultAt u (stackPtr s - BitVec.ofNat 64 layout.outputOffset) ∧
      (∀ r ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15], u.regValue r = t.regValue r) ∧
      (∀ offset len : Nat, offset ≤ 2056 → len ≤ offset + 8 →
        (offset + outputBytes ≤ layout.outputOffset ∨ layout.outputOffset + len ≤ offset) →
        ∀ i < len, u.external[stackPtr s - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]? =
          t.external[stackPtr s - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]?) ∧
      MemoryWriteFrame t u #v[workRegion s 3464] := by
  obtain ⟨v, run, ready, effect⟩ := scalar_call (frameOffset := 2056) pre (by decide) (by decide) state codeOffset disp
    (Nat.le_of_lt codeBound) bytes (by rw [target]; exact entryLow)
    (by rw [target]; exact entryProgram) rip
  rw [target] at effect
  have frame : FrameState s v 32 3464 2064 := state.after_call (frameOffset := 2056) pre (by decide) (by decide) ready effect
  have vin : v.regValue .rsi = stackPtr s - BitVec.ofNat 64 layout.inputOffset :=
    (effect.agrees.read (n := 64) (r := 6) (by simp)).trans input
  have vout : v.regValue .rdi = stackPtr s - BitVec.ofNat 64 layout.outputOffset :=
    (effect.agrees.read (n := 64) (r := 7) (by simp)).trans output
  have ret : (returnBoundary v).rip = Extracted.textAddress + BitVec.ofNat 64 codeOffset + (5 : BitVec 64) := (callEffect_stack effect).1
  have cp : CalleePre v boundary entry 32 outputBytes reserve := by
    apply CalleePre.of_stack pre layout
    · exact frame.bindingsSupported
    · exact frame.machine
    · exact frame.directionFlag
    · exact frame.loaded
    · exact frame.allocated
    · exact effect.rip
    · rw [layoutStack]
      exact frame.rsp
    · exact vin
    · exact vout
    · rw [ret]
      rw [show Extracted.textAddress + BitVec.ofNat 64 codeOffset + (5 : BitVec 64) =
        Extracted.textAddress + BitVec.ofNat 64 (codeOffset+5) by
          rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl]
      exact inProgram_of_textOffset _ codeBound
  have hleft := layout.inputAbove
  rw [layoutStack] at hleft
  have hleftEnd := layout.inputEnd
  have vx : MontgomeryAt v (v.regValue .rsi) x := by
    rw [vin]
    exact ⟨hx.1, hx.2.1, fun i hi => (scalar_call_byte (frameOffset := 2056) (by omega) state effect (by omega) hleftEnd hi).trans (hx.2.2 i hi)⟩
  obtain ⟨fuel,u,run',result,value,tracked⟩ := routine v run effect frame.rsp vin vout cp vx
  have hout := layout.outputAbove
  have capacity := layout.capacity
  rw [layoutStack] at hout capacity
  refine ⟨1+fuel, u, run.trans run', tracked, after_result (frameOffset := 2056) pre frame result (by omega)
    (stack_result_work_frame (frameOffset := 2056) pre frame result vout (by omega) outputSaved (by omega) (by decide)), result.rip.trans ret, vout ▸ value, ?_, ?_, ?_⟩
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
    exact (stack_result_byte (frameOffset := 2056) pre frame result vout (by decide) (by omega) ho hl apart hi).trans
      (scalar_call_byte (frameOffset := 2056) (by omega) state effect ho hl hi)

  · exact memoryWriteFrame_trans (field_call_work_frame (frameOffset := 2056) pre state (by decide) (by decide) effect)
      (stack_result_work_frame (frameOffset := 2056) pre frame result vout (by omega) outputSaved (by omega) (by decide))


end P256.Proofs.Ecdh.Normalize
