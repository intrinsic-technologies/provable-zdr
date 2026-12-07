import P256.Proofs.Ecdh.Initial.Support

set_option autoImplicit false

namespace P256.Proofs.Ecdh.Initial
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program ScalarFrame FieldCall Field

/-- The field selector receives both Montgomery operands and the original choice bit at its pushed entry. -/
theorem select_entry [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {x y : Nat} {select : Bool} (pre : Ecdh.Pre s boundary) (state : Ecdh.Frame s t)
    (site : BinaryCallSite 3464 2056 0x114380 128)
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset)
    (input : t.regValue .rsi = stackPtr s - BitVec.ofNat 64 site.layout.inputOffset)
    (right : t.regValue .rdx = stackPtr s - BitVec.ofNat 64 site.rightOffset)
    (output : t.regValue .rdi = stackPtr s - BitVec.ofNat 64 site.layout.outputOffset)
    (hx : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.layout.inputOffset) x)
    (hy : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.rightOffset) y)
    (choice : (t.regValue .rcx).setWidth 8 = if select then 1 else 0) :
    ∃ v, Advances boundary 1 t v ∧ ReadyToStep v ∧
      (callEffect (fun _ => 0x114380) (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5) t).Holds t v ∧
      BinaryFieldPre v boundary 0x114380 128 ∧ stackPtr v=stackPtr s-2064 ∧
      v.regValue .rsi=stackPtr s-BitVec.ofNat 64 site.layout.inputOffset ∧
      v.regValue .rdx=stackPtr s-BitVec.ofNat 64 site.rightOffset ∧
      v.regValue .rdi=stackPtr s-BitVec.ofNat 64 site.layout.outputOffset ∧
      MontgomeryAt v (v.regValue .rsi) x ∧ MontgomeryAt v (v.regValue .rdx) y ∧
      (v.regValue .rcx).setWidth 8 = if select then 1 else 0 := by
  obtain ⟨v, run, ready, effect⟩ := scalar_call pre.toCalleePre (frameOffset := 2056) (by decide) (by decide) state site.codeOffset site.disp
    (Nat.le_of_lt site.codeBound) site.bytes (by rw [site.target]; exact site.entryLow)
    (by rw [site.target]; exact site.entryProgram) rip
  rw [site.target] at effect
  have frame : FrameState s v 32 3464 2064 := state.after_call (frameOffset := 2056) pre.toCalleePre (by decide) (by decide) ready effect
  have vin : v.regValue .rsi = stackPtr s - BitVec.ofNat 64 site.layout.inputOffset :=
    (effect.agrees.read (n := 64) (r := 6) (by simp)).trans input
  have vright : v.regValue .rdx = stackPtr s - BitVec.ofNat 64 site.rightOffset :=
    (effect.agrees.read (n := 64) (r := 2) (by simp)).trans right
  have vout : v.regValue .rdi = stackPtr s - BitVec.ofNat 64 site.layout.outputOffset :=
    (effect.agrees.read (n := 64) (r := 7) (by simp)).trans output
  have ret : (returnBoundary v).rip = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset + (5 : BitVec 64) := (callEffect_stack effect).1
  have cp : BinaryFieldPre v boundary 0x114380 128 := by
    apply BinaryFieldPre.of_stack pre.toCalleePre site.layout site.rightOffset
    · simpa only [site.stack] using site.rightAbove
    · exact site.rightEnd
    · exact site.rightApart
    · exact frame.bindingsSupported
    · exact frame.machine
    · exact frame.directionFlag
    · exact frame.loaded
    · exact frame.allocated
    · exact effect.rip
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
    exact ⟨hx.1, hx.2.1, fun i hi => (scalar_call_byte (frameOffset := 2056) (by omega) state effect (by omega) hleftEnd hi).trans (hx.2.2 i hi)⟩
  have vy : MontgomeryAt v (v.regValue .rdx) y := by
    rw [vright]
    exact ⟨hy.1, hy.2.1, fun i hi => (scalar_call_byte (frameOffset := 2056) (by omega) state effect (by have := site.rightAbove; omega)
      site.rightEnd hi).trans (hy.2.2 i hi)⟩
  exact ⟨v,run,ready,effect,cp,frame.rsp,vin,vright,vout,vx,vy,
    (congrArg (fun w : BitVec 64 => w.setWidth 8) (effect.agrees.read (n := 64) (r := 1) (by simp))).trans choice⟩

/-- Recover the caller's frame and all disjoint inputs from a result on the measured callee's state. -/
theorem select_return [Bindings] {s t v u : RamState} {boundary : ReturnBoundary} {value : Nat}
    (pre : Ecdh.Pre s boundary) (state : Ecdh.Frame s t)
    (site : BinaryCallSite 3464 2056 0x114380 128) (one : Advances boundary 1 t v) (ready : ReadyToStep v)
    (effect : (callEffect (fun _ => 0x114380) (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5) t).Holds t v)
    (output : v.regValue .rdi=stackPtr s-BitVec.ofNat 64 site.layout.outputOffset)
    (result : CalleeResult v u boundary 32 128) (out : MontgomeryAt u (v.regValue .rdi) value) :
    SelectResult s t u boundary (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5) site.layout.outputOffset value := by
  have frame : FrameState s v 32 3464 2064 := state.after_call (frameOffset := 2056) pre.toCalleePre (by decide) (by decide) ready effect
  have below := site.layout.outputAbove
  rw [site.stack] at below
  obtain ⟨k,run⟩ := result.execution
  refine ⟨after_result (frameOffset := 2056) pre.toCalleePre frame result (by decide)
    (stack_result_work_frame (frameOffset := 2056) pre.toCalleePre frame result output (by omega) site.outputSaved (by decide) (by decide)),
    ⟨1+k,one.trans run⟩,result.rip.trans (callEffect_stack effect).1,output ▸ out,?_,?_⟩
  · intro r hr
    apply (result.calleeSaved r hr).trans
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact effect.agrees.read (n := 64) (r := 3) (by simp)
    · exact effect.agrees.read (n := 64) (r := 5) (by simp)
    · exact effect.agrees.read (n := 64) (r := 12) (by simp)
    · exact effect.agrees.read (n := 64) (r := 13) (by simp)
    · exact effect.agrees.read (n := 64) (r := 14) (by simp)
    · exact effect.agrees.read (n := 64) (r := 15) (by simp)
  · intro offset len ho hl apart i hi
    exact (stack_result_byte (frameOffset := 2056) pre.toCalleePre frame result output (by decide) (by omega) ho hl apart hi).trans
      (scalar_call_byte (frameOffset := 2056) (by decide) state effect ho hl hi)

end P256.Proofs.Ecdh.Initial
