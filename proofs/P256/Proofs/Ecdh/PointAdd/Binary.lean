import P256.Proofs.Program.FieldCall.Binary
import P256.Proofs.Projective.Add.Call.Sites

set_option autoImplicit false
namespace P256.Proofs.Projective.Add.Call
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Program.FieldCall P256.Proofs.Field

abbrev BinaryResult [Bindings] {entry : BitVec 64} {reserve : Nat} (op : Nat → Nat → Nat) (s t u : RamState) (site : Program.FieldCall.BinaryCallSite 920 632 entry reserve) (x y : Nat) : Prop :=
    FrameState s u 96 920 632 ∧
      u.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset + (5 : BitVec 64) ∧
      MontgomeryAt u (stackPtr s - BitVec.ofNat 64 site.layout.outputOffset) (op x y) ∧
      (∀ r ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15], u.regValue r = t.regValue r) ∧
      (∀ offset len : Nat, offset ≤ 632 → len ≤ offset + 8 →
        (offset + 32 ≤ site.layout.outputOffset ∨ site.layout.outputOffset + len ≤ offset) →
        ∀ i < len, u.external[stackPtr s - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]? =
          t.external[stackPtr s - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]?) ∧
      MemoryWriteFrame t u #v[workRegion s 920]

theorem binaryTracked [Bindings] {entry : BitVec 64} {reserve : Nat} {op : Nat → Nat → Nat} {s t : RamState} {boundary : ReturnBoundary} {x y : Nat}
    {atStep : Nat → RamState → Prop} (pre : CalleePre s boundary 0x1051f0 96 96 920)
    (state : FrameState s t 96 920 632) (site : Program.FieldCall.BinaryCallSite 920 632 entry reserve)
    (routine : ∀ v, Advances boundary 1 t v →
      (callEffect (fun _ => entry) (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5) t).Holds t v →
      stackPtr v = stackPtr s-640 → v.regValue .rsi = stackPtr s-BitVec.ofNat 64 site.layout.inputOffset →
      v.regValue .rdx = stackPtr s-BitVec.ofNat 64 site.rightOffset →
      v.regValue .rdi = stackPtr s-BitVec.ofNat 64 site.layout.outputOffset → BinaryFieldPre v boundary entry reserve →
      MontgomeryAt v (v.regValue .rsi) x → MontgomeryAt v (v.regValue .rdx) y →
      ∃ n u, Advances boundary n v u ∧ CalleeResult v u boundary 32 reserve ∧
        MontgomeryAt u (v.regValue .rdi) (op x y) ∧ atStep (1+n) u)
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset)
    (input : t.regValue .rsi = stackPtr s - BitVec.ofNat 64 site.layout.inputOffset)
    (right : t.regValue .rdx = stackPtr s - BitVec.ofNat 64 site.rightOffset)
    (output : t.regValue .rdi = stackPtr s - BitVec.ofNat 64 site.layout.outputOffset)
    (hx : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.layout.inputOffset) x)
    (hy : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.rightOffset) y) :
    ∃ k u, Advances boundary k t u ∧ atStep k u ∧ BinaryResult op s t u site x y := by
  obtain ⟨v, run, ready, effect⟩ := scalar_call (frameOffset := 632) pre (by decide) (by decide) state site.codeOffset site.disp
    (Nat.le_of_lt site.codeBound) site.bytes (by rw [site.target]; exact site.entryLow)
    (by rw [site.target]; exact site.entryProgram) rip
  rw [site.target] at effect
  have frame : FrameState s v 96 920 640 := state.after_call (frameOffset := 632) pre (by decide) (by decide) ready effect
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
    exact ⟨hx.1, hx.2.1, fun i hi => (scalar_call_byte (frameOffset := 632) (by omega) state effect (by omega) hleftEnd hi).trans (hx.2.2 i hi)⟩
  have vy : MontgomeryAt v (v.regValue .rdx) y := by
    rw [vright]
    exact ⟨hy.1, hy.2.1, fun i hi => (scalar_call_byte (frameOffset := 632) (by omega) state effect (by have := site.rightAbove; omega)
      site.rightEnd hi).trans (hy.2.2 i hi)⟩
  obtain ⟨fuel,u,run',result,value,tracked⟩ := routine v run effect frame.rsp vin vright vout cp vx vy
  have hout := site.layout.outputAbove
  have cap := site.layout.capacity
  rw [site.stack] at hout cap
  refine ⟨1+fuel, u, run.trans run', tracked, after_result pre frame result
    (stack_result_work_frame pre frame result vout (by omega) site.outputSaved (by omega)), result.rip.trans ret, vout ▸ value, ?_, ?_, ?_⟩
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
    exact (stack_result_byte pre frame result vout (by omega) ho hl apart hi).trans
      (scalar_call_byte (frameOffset := 632) (by omega) state effect ho hl hi)

  · exact memoryWriteFrame_trans (field_call_work_frame pre state effect)
      (stack_result_work_frame pre frame result vout (by omega) site.outputSaved (by omega))


end P256.Proofs.Projective.Add.Call
