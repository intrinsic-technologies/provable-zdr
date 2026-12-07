import P256.Proofs.PublicPoint.Normalize.Coordinates.X
import P256.Proofs.PublicPoint.Normalize.Coordinates.YCopy

set_option autoImplicit false

namespace P256.Proofs.PublicPoint.Normalize

open P256.Spec.Program P256.Spec.Program.Routines Program Program.ScalarFrame Field
open Prelude X86 X86.Machine X86.UserProcess X86Proofs Standards.SECG.ECC
open P256.Spec.Operations (domain)
open Coordinates

theorem y_product_tracked [Bindings] {s t : RamState} {boundary : ReturnBoundary} {point : Projective}
    (pre : CalleePre s boundary 0x10e6f0 32 65 3352) (st : XProduct s t boundary point) {atStep : Nat → RamState → Prop}
    (routine : ∀ a, Advances boundary 11 t a → stackPtr a = stackPtr s - 1944 →
      FieldCall.BinaryContinuation s a boundary ySite point.y (Curve.inverse domain.p point.z)
        (fun x y => x*y % domain.p) (fun n u => atStep (11+n) u)) :
    ∃ fuel u, Advances boundary fuel t u ∧ Coordinates s u boundary point ∧ atStep fuel u := by
  obtain ⟨t1,run1,st1,ip1,value1,ag1⟩ := copy_coordinate_counted pre st.toFrameState
    (YCopy.copy_checked boundary pre.outerBoundary _
      (_root_.Crypto.BlockRow.ignore YCopy.yCoordinateRows).checked) (entryOffset := 0xe9fc) (sourceOffset := 96)
    (by decide) (by decide +kernel) (by decide) rfl rfl st.rip st.y
  have x1 := copy_preserves ag1 (by unfold OffsetsApart; decide +kernel) st.x
  have z1 := copy_preserves ag1 (by unfold OffsetsApart; decide +kernel) st.inverse
  obtain ⟨t2,run2,st2,e2,ext2⟩ := y_setup_exact st1 pre.outerBoundary ip1
  have regs2 := e2.writes
  change t2.regValue .rdi = stackPtr t1 + 32 ∧
    t2.regValue .rsi = stackPtr t1 + 264 ∧
    t2.regValue .rdx = t1.regValue .r14 at regs2
  have r141 : t1.regValue .r14 = stackPtr s - 1712 :=
    (ag1.read (n := 64) (r := 14) (by simp [Copy32.components])).trans st.r14
  have addr264 : stackPtr t1 + 264 = stackPtr s - 1680 :=
    scalar_stack_address st1.rsp (by decide) (by decide)
  have addr32 : stackPtr t1 + 32 = stackPtr s - 1912 :=
    scalar_stack_address st1.rsp (by decide) (by decide)
  obtain ⟨n3,u,run3,tracked,st3,ip3,value3,regs3,bytes3,_⟩ :=
    FieldCall.binary_call_tracked pre st2 ySite
      (op := fun x y => x*y % domain.p) (routine _ (run1.trans run2) st2.rsp)
      e2.rip
      (regs2.2.1.trans addr264) (regs2.2.2.trans r141) (regs2.1.trans addr32)
      (value1.of_bytes_eq (by intro i hi; rw [ext2]; rfl))
      (z1.of_bytes_eq (by intro i hi; rw [ext2]; rfl))
  have x3 : MontgomeryAt u (stackPtr s - 912)
      (point.x * Curve.inverse domain.p point.z % domain.p) := by
    apply x1.of_bytes_eq
    intro i hi
    simpa only [ext2, BitVec.ofNat_eq_ofNat] using bytes3 912 32 (by decide) (by decide) (by decide) i hi
  have bp2 : t2.regValue .rbp = t.regValue .rbp :=
    (e2.agrees.read (n := 64) (r := 5) (by simp [yEffect,Effect.components])).trans
      (ag1.read (n := 64) (r := 5) (by simp [Copy32.components]))
  have bx2 : t2.regValue .rbx = t.regValue .rbx :=
    (e2.agrees.read (n := 64) (r := 3) (by simp [yEffect,Effect.components])).trans
      (ag1.read (n := 64) (r := 3) (by simp [Copy32.components]))
  have r152 : t2.regValue .r15 = stackPtr s - 912 :=
    (e2.agrees.read (n := 64) (r := 15) (by simp [yEffect,Effect.components])).trans
      ((ag1.read (n := 64) (r := 15) (by simp [Copy32.components])).trans st.r15)
  obtain ⟨n0,run0⟩ := st.execution
  refine ⟨11+n3,u,(run1.trans run2).trans run3,?_,tracked⟩
  refine ⟨st3,⟨n0+8+3+n3,((run0.trans run1).trans run2).trans run3⟩,ip3,
    (regs3 .rbx (by simp)).trans (bx2.trans st.output),x3,value3,?_,
    (regs3 .r15 (by simp)).trans r152⟩
  rw [regs3 .rbp (by simp),bp2]
  exact st.choice

theorem coordinates [Bindings] {s t : RamState} {boundary : ReturnBoundary} {point : Projective}
    (pre : CalleePre s boundary 0x10e6f0 32 65 3352) (state : Selected s t boundary point) :
    ∃ u, Coordinates s u boundary point := by
  obtain ⟨v,st⟩ := x_product pre state
  obtain ⟨_,u,_,result,_⟩ := y_product_tracked (atStep := fun _ _ => True) pre st (fun _ _ _ c _ _ _ _ _ _ _ nested left right => by
    obtain ⟨u,result,value⟩ := field_mul_correct nested left right
    obtain ⟨count,steps⟩ := result.execution
    exact ⟨count,u,steps,result,value,trivial⟩)
  exact ⟨u,result⟩

end P256.Proofs.PublicPoint.Normalize
