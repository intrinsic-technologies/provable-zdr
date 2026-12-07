import P256.Proofs.Ecdh.Interface
import P256.Proofs.Program.FieldCall.Binary
import P256.Proofs.Field.Montgomery

set_option autoImplicit false
namespace P256.Proofs.Ecdh.Normalize
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program ScalarFrame FieldCall Field

abbrev ProductResult [Bindings] (s t u : RamState) (site : BinaryCallSite 3464 2056 0x113890 280) (x y : Nat) : Prop :=
    Ecdh.Frame s u ∧
      u.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset + (5 : BitVec 64) ∧
      MontgomeryAt u (stackPtr s - BitVec.ofNat 64 site.layout.outputOffset) (x*y % Operations.domain.p) ∧
      (∀ r ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15], u.regValue r = t.regValue r) ∧
      (∀ offset len : Nat, offset ≤ 2056 → len ≤ offset + 8 →
        (offset + 32 ≤ site.layout.outputOffset ∨ site.layout.outputOffset + len ≤ offset) →
        ∀ i < len, u.external[stackPtr s - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]? =
          t.external[stackPtr s - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]?) ∧
      MemoryWriteFrame t u #v[workRegion s 3464]

def MultiplyAfter [Bindings] (s origin : RamState) (b : ReturnBoundary) (count : Nat)
    (site : BinaryCallSite 3464 2056 0x113890 280) (atReturn : Nat → RamState → Prop) : Prop :=
  ∀ {x y : Nat} (t : RamState), Advances b count origin t → Ecdh.Frame s t → ∀
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset)
    (input : t.regValue .rsi = stackPtr s - BitVec.ofNat 64 site.layout.inputOffset)
    (right : t.regValue .rdx = stackPtr s - BitVec.ofNat 64 site.rightOffset)
    (output : t.regValue .rdi = stackPtr s - BitVec.ofNat 64 site.layout.outputOffset)
    (hx : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.layout.inputOffset) x)
    (hy : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.rightOffset) y),
    ∃ n u, Advances b n t u ∧ atReturn (count+n) u ∧ ProductResult s t u site x y

theorem multiplyAfterRaw [Bindings] {s origin : RamState} {b : ReturnBoundary} {count : Nat}
    {site : BinaryCallSite 3464 2056 0x113890 280} (pre : CalleePre s b 0x100000 32 32 3464) :
    MultiplyAfter s origin b count site (fun _ _ => True) := by
  intro x y t _ frame rip src right out hx hy
  obtain ⟨n,u,run,result⟩ := binary_call (op := fun a b => a*b % Operations.domain.p) pre frame site
    (fun _ cp left right => field_mul_correct cp left right) rip src right out hx hy
  exact ⟨n,u,run,trivial,result⟩

theorem multiply_tracked [Bindings] {s t : RamState} {boundary : ReturnBoundary} {x y : Nat}
    {atStep : Nat → RamState → Prop} (pre : CalleePre s boundary 0x100000 32 32 3464)
    (state : Ecdh.Frame s t) (site : BinaryCallSite 3464 2056 0x113890 280)
    (routine : ∀ v, Advances boundary 1 t v →
      (callEffect (fun _ => 0x113890) (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5) t).Holds t v →
      stackPtr v = stackPtr s-2064 → v.regValue .rsi = stackPtr s-BitVec.ofNat 64 site.layout.inputOffset →
      v.regValue .rdx = stackPtr s-BitVec.ofNat 64 site.rightOffset →
      v.regValue .rdi = stackPtr s-BitVec.ofNat 64 site.layout.outputOffset → BinaryFieldPre v boundary 0x113890 280 →
      MontgomeryAt v (v.regValue .rsi) x → MontgomeryAt v (v.regValue .rdx) y →
      ∃ n u, Advances boundary n v u ∧ CalleeResult v u boundary 32 280 ∧
        MontgomeryAt u (v.regValue .rdi) (x*y % Operations.domain.p) ∧ atStep (1+n) u)
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset)
    (input : t.regValue .rsi = stackPtr s - BitVec.ofNat 64 site.layout.inputOffset)
    (right : t.regValue .rdx = stackPtr s - BitVec.ofNat 64 site.rightOffset)
    (output : t.regValue .rdi = stackPtr s - BitVec.ofNat 64 site.layout.outputOffset)
    (hx : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.layout.inputOffset) x)
    (hy : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.rightOffset) y) :
    ∃ k u, Advances boundary k t u ∧ atStep k u ∧ ProductResult s t u site x y := by
  obtain ⟨v, run, ready, effect⟩ := scalar_call (frameOffset := 2056) pre (by decide) (by decide) state site.codeOffset site.disp
    (Nat.le_of_lt site.codeBound) site.bytes (by rw [site.target]; exact site.entryLow)
    (by rw [site.target]; exact site.entryProgram) rip
  rw [site.target] at effect
  have frame : FrameState s v 32 3464 2064 := state.after_call (frameOffset := 2056) pre (by decide) (by decide) ready effect
  have vin : v.regValue .rsi = stackPtr s - BitVec.ofNat 64 site.layout.inputOffset :=
    (effect.agrees.read (n := 64) (r := 6) (by simp)).trans input
  have vright : v.regValue .rdx = stackPtr s - BitVec.ofNat 64 site.rightOffset :=
    (effect.agrees.read (n := 64) (r := 2) (by simp)).trans right
  have vout : v.regValue .rdi = stackPtr s - BitVec.ofNat 64 site.layout.outputOffset :=
    (effect.agrees.read (n := 64) (r := 7) (by simp)).trans output
  have ret : (returnBoundary v).rip = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset + (5 : BitVec 64) := (callEffect_stack effect).1
  have cp : BinaryFieldPre v boundary 0x113890 280 := by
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
    exact ⟨hx.1, hx.2.1, fun i hi => (scalar_call_byte (frameOffset := 2056) (by omega) state effect (by omega) hleftEnd hi).trans (hx.2.2 i hi)⟩
  have vy : MontgomeryAt v (v.regValue .rdx) y := by
    rw [vright]
    exact ⟨hy.1, hy.2.1, fun i hi => (scalar_call_byte (frameOffset := 2056) (by omega) state effect (by have := site.rightAbove; omega)
      site.rightEnd hi).trans (hy.2.2 i hi)⟩
  obtain ⟨fuel,u,run',result,value,tracked⟩ := routine v run effect frame.rsp vin vright vout cp vx vy
  have hout := site.layout.outputAbove
  rw [site.stack] at hout
  refine ⟨1+fuel, u, run.trans run', tracked, after_result (frameOffset := 2056) pre frame result (by omega)
    (stack_result_work_frame (frameOffset := 2056) pre frame result vout (by omega) site.outputSaved (by omega) (by decide)), result.rip.trans ret, vout ▸ value, ?_, ?_, ?_⟩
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
      (stack_result_work_frame (frameOffset := 2056) pre frame result vout (by omega) site.outputSaved (by omega) (by decide))


end P256.Proofs.Ecdh.Normalize
