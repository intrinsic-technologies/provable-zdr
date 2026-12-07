import P256.Proofs.Field.Add.Correct
import P256.Proofs.Field.Jump

set_option autoImplicit false

namespace P256.Proofs.Field

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

/-- The measured dispatch jump leaves the field arguments, return slot and scratch frame intact. -/
theorem field_add_jump [Bindings] {s : RamState} {boundary : ReturnBoundary} (pre : AddPre s boundary) :
    ∃ t, Advances boundary 1 s t ∧ AgreesExcept [.rip] s t ∧ BinaryFieldPre t boundary 0x113e10 16 := by
  obtain ⟨t, run, ready, effect⟩ :=
    (jmp_rel32_effect_step 0x1137c0 1611 (by decide +kernel)).advances
      (readyToStep pre.machine pre.bindingsSupported)
      (programText_slice (programLoaded_codeIn pre.loaded) 0x137c0 _
        (by decide) (by decide +kernel)) pre.rip
      (boundary_ne_program pre.outerBoundary (inProgram_of_textOffset 0x13e10 (by decide)))
  exact ⟨t, run, effect.agrees, pre.after_rip ready effect.agrees effect.rip⟩

theorem field_add_correct_exact [Bindings] {s : RamState} {boundary : ReturnBoundary}
    {x y : Nat} (pre : AddPre s boundary)
    (left : MontgomeryAt s (s.regValue .rsi) x)
    (right : MontgomeryAt s (s.regValue .rdx) y) :
    ∃ t, CalleeResult s t boundary 32 16 ∧
      MontgomeryAt t (s.regValue .rdi) ((x+y) % Operations.domain.p) ∧
      Advances boundary 78 s t ∧
      ∃ a z, Advances boundary 76 s a ∧ stackPtr a = stackPtr s - 8 ∧
        Advances boundary 77 s z ∧ z.RIP = 0x113f1a ∧
        stackPtr z = stackPtr s ∧ stackTop z = (returnBoundary s).rip := by
  obtain ⟨t, run, ag, next⟩ := field_add_jump pre
  have memory := ag.external (by simp [Component.Covers])
  have source : t.regValue .rsi = s.regValue .rsi := ag.read (n := 64) (r := 6) (by simp)
  have other : t.regValue .rdx = s.regValue .rdx := ag.read (n := 64) (r := 2) (by simp)
  have output : t.regValue .rdi = s.regValue .rdi := ag.read (n := 64) (r := 7) (by simp)
  have lp : MontgomeryAt t (t.regValue .rsi) x := by
    simpa only [MontgomeryAt, SecretKeyFromBytes.Scalar.Nat256At, memory, source] using left
  have rp : MontgomeryAt t (t.regValue .rdx) y := by
    simpa only [MontgomeryAt, SecretKeyFromBytes.Scalar.Nat256At, memory, other] using right
  obtain ⟨u, result, value, body, a, z, pop, popSP, beforeRet, ip, sp, word⟩ := field_add_body_correct_exact next lp rp
  have stack : stackPtr t = stackPtr s := ag.read (n := 64) (r := 4) (by simp)
  have top : (returnBoundary t).rip = (returnBoundary s).rip := by
    change memLoad t.external (stackPtr t) 64 = memLoad s.external (stackPtr s) 64
    rw [memory, stack]
  exact ⟨u, result_prepend_rip result run ag, output ▸ value, run.trans body, a, z, run.trans pop,
    (by rw [popSP,stack]), run.trans beforeRet, ip, sp.trans stack, word.trans top⟩

theorem field_add_correct [Bindings] {s : RamState} {boundary : ReturnBoundary}
    {x y : Nat} (pre : AddPre s boundary)
    (left : MontgomeryAt s (s.regValue .rsi) x)
    (right : MontgomeryAt s (s.regValue .rdx) y) :
    ∃ t, CalleeResult s t boundary 32 16 ∧
      MontgomeryAt t (s.regValue .rdi) ((x+y) % Operations.domain.p) := by
  obtain ⟨t, result, value, _⟩ := field_add_correct_exact pre left right
  exact ⟨t, result, value⟩

end P256.Proofs.Field
