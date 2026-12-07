import P256.Proofs.Field.Add.Return

set_option autoImplicit false

namespace P256.Proofs.Field

open P256.Proofs.Program
open P256.Spec P256.Spec.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem field_add_body_correct_exact [Bindings] {s : RamState} {boundary : ReturnBoundary}
    {x y : Nat} (pre : BinaryFieldPre s boundary 0x113e10 16)
    (left : MontgomeryAt s (s.regValue .rsi) x)
    (right : MontgomeryAt s (s.regValue .rdx) y) :
    ∃ t, CalleeResult s t boundary 32 16 ∧
      MontgomeryAt t (s.regValue .rdi) ((x+y) % Operations.domain.p) ∧
      Advances boundary 77 s t ∧
      ∃ a z, Advances boundary 75 s a ∧ stackPtr a = stackPtr s - 8 ∧
        Advances boundary 76 s z ∧ z.RIP = 0x113f1a ∧
        stackPtr z = stackPtr s ∧ stackTop z = (returnBoundary s).rip := by
  obtain ⟨t, entry⟩ := Add.entry_correct pre
  have bp := Add.body_pre pre entry.agrees entry.rip entry.rsp
  obtain ⟨u, execution, ready, _, rip, frame, trace⟩ :=
    Add.body_correct_exact pre.outerBoundary entry.ready entry.loaded bp
  have lp := Add.prologue_nat256 pre.toCalleePre entry.agrees pre.inputBounded
    (pre.separation (0 : Fin 3) (2 : Fin 3) (by decide)) left.2
  have rp := Add.prologue_nat256 pre.toCalleePre entry.agrees pre.rightBounded pre.rightStack right.2
  have lreg : t.regValue .rsi = s.regValue .rsi :=
    entry.agrees.read (n := 64) (r := 6) (by simp [Add.prologueComponents])
  have rreg : t.regValue .rdx = s.regValue .rdx :=
    entry.agrees.read (n := 64) (r := 2) (by simp [Add.prologueComponents])
  have lv : (readLimbs t (t.regValue .rsi)).toNat = x*2^256 % Operations.domain.p := by
    rw [lreg]
    exact readLimbs_toNat lp
  have rv : (readLimbs t (t.regValue .rdx)).toNat = y*2^256 % Operations.domain.p := by
    rw [rreg]
    exact readLimbs_toNat rp
  obtain ⟨final, result, output, run, beforeRet⟩ := Add.finish_body_exact pre entry execution ready rip frame
  have value := Add.add_montgomery _ _ x y lv rv
  rw [Add.body_value trace, value] at output
  exact ⟨final, result, ⟨Nat.mod_lt _ Montgomery.p_pos, output⟩, run, beforeRet⟩

theorem field_add_body_correct [Bindings] {s : RamState} {boundary : ReturnBoundary}
    {x y : Nat} (pre : BinaryFieldPre s boundary 0x113e10 16)
    (left : MontgomeryAt s (s.regValue .rsi) x)
    (right : MontgomeryAt s (s.regValue .rdx) y) :
    ∃ t, CalleeResult s t boundary 32 16 ∧
      MontgomeryAt t (s.regValue .rdi) ((x+y) % Operations.domain.p) := by
  obtain ⟨t, result, value, _⟩ := field_add_body_correct_exact pre left right
  exact ⟨t, result, value⟩

end P256.Proofs.Field
