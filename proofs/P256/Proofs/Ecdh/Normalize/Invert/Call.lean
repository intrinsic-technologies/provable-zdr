import P256.Proofs.Ecdh.Normalize.Invert.Setup
import P256.Proofs.Program.FieldCall.Unary
import P256.Proofs.Field.Inverse

set_option autoImplicit false
namespace P256.Proofs.Ecdh.Normalize
open P256.Spec P256.Spec.Program P256.Spec.Operations Standards.SECG.ECC Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program Program.ScalarFrame Program.FieldCall

structure Inverted [Bindings] (s t : RamState) (boundary : ReturnBoundary)
    (point : Projective) : Prop extends FrameState s t 32 3464 2056 where
  execution : ∃ fuel, Advances boundary fuel s t
  rip : t.RIP = 0x100355
  output : t.regValue .rbx = s.regValue .rdi
  projective : ProjectiveAt t (stackPtr s - 1904) point
  inverse : Field.MontgomeryAt t (stackPtr s - 1976) (Curve.inverse domain.p point.z)
  choice : t.external[stackPtr s - 1944]? = some (if point.z = 0 then 0 else 1)
  r15 : t.regValue .r15 = stackPtr s - 1976

def inverseLayout : StackCallLayout 3464 32 40 880 :=
  ⟨2064, 1840, 1976, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The result read by the caller of the inverse operation, including its nonzero flag. -/
def InverseValue (z : Nat) (u : RamState) (addr : BitVec 64) : Prop :=
  Field.MontgomeryAt u addr (Curve.inverse domain.p z) ∧ u.external[addr+32]? = some (if z=0 then 0 else 1)

theorem invert_with [Bindings] {s t : RamState} {boundary : ReturnBoundary} {point : Projective}
    (pre : CalleePre s boundary 0x100000 32 32 3464)
    (state : Multiplied s t point) (execution : ∃ fuel, Advances boundary fuel s t)
    {atReturn : Nat → RamState → Prop} (invoke : ∀ v, Advances boundary 3 t v → Ecdh.Frame s v →
      v.RIP = 0x100350 → v.regValue .rsi = stackPtr s-1840 → v.regValue .rdi = stackPtr s-1976 →
      Field.MontgomeryAt v (stackPtr s-1840) point.z →
      ∃ m u, Advances boundary m v u ∧ atReturn (3+m) u ∧ Ecdh.Frame s u ∧ u.RIP = 0x100355 ∧
        InverseValue point.z u (stackPtr s-1976) ∧
        (∀ r ∈ [Syntax.Reg.rbx,.rbp,.r12,.r13,.r14,.r15], u.regValue r = v.regValue r) ∧
        (∀ i < 96, u.external[stackPtr s-1904+BitVec.ofNat 64 i]? = v.external[stackPtr s-1904+BitVec.ofNat 64 i]?)) :
    ∃ k u, Advances boundary k t u ∧ atReturn k u ∧ Inverted s u boundary point := by
  obtain ⟨v,run,frame,effect,memory⟩ := inverse_setup_exact pre state.toFrameState state.rip
  have args := effect.writes
  simp only [inverseSetupEffect, Write.AllHold] at args
  have src : v.regValue .rsi = stackPtr s - 1840 := by
    exact args.1.trans (scalar_stack_address state.rsp (by decide) (by decide))
  have dst : v.regValue .rdi = stackPtr s - 1976 := by
    exact args.2.2.trans (scalar_stack_address state.rsp (by decide) (by decide))
  have original : ProjectiveAt t (stackPtr s - 1904) point := by
    simpa only [frameBase, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
      BitVec.reduceAdd] using state.value
  have hx : Field.MontgomeryAt v (stackPtr s - 1840) point.z := by
    have hz := original.2.2
    rw [show stackPtr s - 1904 + 64 = stackPtr s - 1840 by simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] at hz
    exact hz.of_bytes_eq (by intro i hi; rw [memory])
  obtain ⟨m,u,called,atU,finished,rip,value,saved,bytes⟩ := invoke v run frame effect.rip src dst hx
  refine ⟨3+m,u,run.trans called,atU,finished,?_,rip,?_,?_,value.1,?_,?_⟩
  · obtain ⟨fuel,previous⟩ := execution
    exact ⟨fuel+3+m,(previous.trans run).trans called⟩
  · exact (saved .rbx (by simp)).trans
      ((effect.agrees.read (n := 64) (r := 3) (by simp [inverseSetupEffect, Effect.components])).trans state.output)
  · apply original.of_bytes_eq
    intro i hi
    exact (bytes i hi).trans
      (by rw [memory])
  · have hflag : u.external[stackPtr s - 1976 + 32]? = some (if point.z = 0 then 0 else 1) := value.2
    rw [show stackPtr s - 1976 + 32 = stackPtr s - 1944 by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] at hflag
    exact hflag
  · exact (saved .r15 (by simp)).trans
      (args.2.1.trans (scalar_stack_address state.rsp (by decide) (by decide)))

theorem invert [Bindings] {s t : RamState} {boundary : ReturnBoundary} {point : Projective}
    (pre : CalleePre s boundary 0x100000 32 32 3464)
    (state : Multiplied s t point) (execution : ∃ fuel, Advances boundary fuel s t) :
    ∃ u, Inverted s u boundary point := by
  obtain ⟨_,u,_,_,result⟩ := invert_with (atReturn := fun _ _ => True) pre state execution (by
    intro v _ frame ip src dst hx
    obtain ⟨m,u,run,finished,rip,value,saved,bytes,_⟩ := unary_call
      (resultAt := fun u address => Field.MontgomeryAt u address (Curve.inverse domain.p point.z) ∧
        u.external[address + 32]? = some (if point.z = 0 then 0 else 1))
      pre frame inverseLayout rfl (by decide) 0x350 0x13d3b (by decide)
      (by decide +kernel) (by decide) (by decide)
      (inProgram_of_textOffset 0x14090 (by decide))
      (fun v cp hv => Field.Inverse.inverse_correct cp hv)
      ip src dst hx
    exact ⟨m,u,run,trivial,finished,rip,value,saved,bytes 1904 96 (by decide) (by decide) (Or.inl (by decide))⟩)
  exact ⟨u,result⟩

end P256.Proofs.Ecdh.Normalize
