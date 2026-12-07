import P256.Proofs.PublicPoint.Normalize.Coordinates.Support
import P256.Proofs.PublicPoint.Normalize.Coordinates.XCopy
import P256.Proofs.PublicPoint.Normalize.Coordinates.Registers
import P256.Proofs.PublicPoint.Normalize.Coordinates.Sites
import P256.Proofs.Field.Montgomery

set_option autoImplicit false

namespace P256.Proofs.PublicPoint.Normalize.Coordinates

open P256.Spec.Program P256.Spec.Program.Routines Program Program.ScalarFrame Field
open Prelude X86 X86.Machine X86.UserProcess X86Proofs Standards.SECG.ECC
open P256.Spec.Operations (domain)

structure XProduct [Bindings] (s t : RamState) (boundary : ReturnBoundary)
    (point : Projective) : Prop extends FrameState s t 65 3352 1944 where
  execution : ∃ fuel, Advances boundary fuel s t
  rip : t.RIP = 0x10e9fc
  output : t.regValue .rbx = s.regValue .rdi
  x : MontgomeryAt t (stackPtr s - 912) (point.x * Curve.inverse domain.p point.z % domain.p)
  y : MontgomeryAt t (stackPtr s - 1848) point.y
  inverse : MontgomeryAt t (stackPtr s - 1712) (Curve.inverse domain.p point.z)
  choice : (t.regValue .rbp).setWidth 8 = if point.z = 0 then 0 else 1
  r14 : t.regValue .r14 = stackPtr s - 1712
  r15 : t.regValue .r15 = stackPtr s - 912

theorem x_product_tracked [Bindings] {s t : RamState} {boundary : ReturnBoundary} {point : Projective}
    (pre : CalleePre s boundary 0x10e6f0 32 65 3352) (state : Selected s t boundary point) {atStep : Nat → RamState → Prop}
    (routine : ∀ a, Advances boundary 12 t a → stackPtr a = stackPtr s - 1944 →
      FieldCall.BinaryContinuation s a boundary xSite point.x (Curve.inverse domain.p point.z)
        (fun x y => x*y % domain.p) (fun n u => atStep (12+n) u)) :
    ∃ fuel u, Advances boundary fuel t u ∧ XProduct s u boundary point ∧ atStep fuel u := by
  obtain ⟨t1,run1,st1,ip1,value1,ag1⟩ := copy_coordinate_counted pre state.toFrameState
    (XCopy.copy_checked boundary pre.outerBoundary _
      (_root_.Crypto.BlockRow.ignore XCopy.xCoordinateRows).checked) (entryOffset := 0xe9ad) (sourceOffset := 64)
    (by decide) (by decide +kernel) (by decide) rfl rfl state.rip state.projective.1
  have y0 : MontgomeryAt t (stackPtr s - 1848) point.y := by
    have h := state.projective.2.1
    simpa only [show stackPtr s - 1880 + 32 = stackPtr s - 1848 by
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl] using h
  have y1 := copy_preserves ag1 (by unfold OffsetsApart; decide +kernel) y0
  have z1 := copy_preserves ag1 (by unfold OffsetsApart; decide +kernel) state.inverse
  obtain ⟨t2,run2,st2,e2,ext2⟩ := x_setup_exact st1 pre.outerBoundary ip1
  have regs2 := e2.writes
  change t2.regValue .r15 = stackPtr t1 + 1032 ∧
    t2.regValue .rsi = stackPtr t1 + 264 ∧
    t2.regValue .rdi = stackPtr t1 + 1032 ∧
    t2.regValue .rdx = t1.regValue .r14 at regs2
  have r141 : t1.regValue .r14 = stackPtr s - 1712 :=
    (ag1.read (n := 64) (r := 14) (by simp [Copy32.components])).trans state.r14
  have addr264 : stackPtr t1 + 264 = stackPtr s - 1680 :=
    scalar_stack_address st1.rsp (by decide) (by decide)
  have addr1032 : stackPtr t1 + 1032 = stackPtr s - 912 :=
    scalar_stack_address st1.rsp (by decide) (by decide)
  obtain ⟨n3,u,run3,tracked,st3,ip3,value3,regs3,bytes3,_⟩ :=
    FieldCall.binary_call_tracked pre st2 xSite
      (op := fun x y => x*y % domain.p) (routine _ (run1.trans run2) st2.rsp)
      e2.rip
      (regs2.2.1.trans addr264) (regs2.2.2.2.trans r141) (regs2.2.2.1.trans addr1032)
      (value1.of_bytes_eq (by intro i hi; rw [ext2]; rfl))
      (z1.of_bytes_eq (by intro i hi; rw [ext2]; rfl))
  have y3 : MontgomeryAt u (stackPtr s - 1848) point.y := by
    apply y1.of_bytes_eq
    intro i hi
    simpa only [ext2, BitVec.ofNat_eq_ofNat] using bytes3 1848 32 (by decide) (by decide) (by decide) i hi
  have z3 : MontgomeryAt u (stackPtr s - 1712) (Curve.inverse domain.p point.z) := by
    apply z1.of_bytes_eq
    intro i hi
    simpa only [ext2, BitVec.ofNat_eq_ofNat] using bytes3 1712 32 (by decide) (by decide) (by decide) i hi
  have bp2 : t2.regValue .rbp = t.regValue .rbp :=
    (e2.agrees.read (n := 64) (r := 5) (by simp [xEffect,Effect.components])).trans
      (ag1.read (n := 64) (r := 5) (by simp [Copy32.components]))
  have bx2 : t2.regValue .rbx = t.regValue .rbx :=
    (e2.agrees.read (n := 64) (r := 3) (by simp [xEffect,Effect.components])).trans
      (ag1.read (n := 64) (r := 3) (by simp [Copy32.components]))
  have r142 : t2.regValue .r14 = stackPtr s - 1712 :=
    (e2.agrees.read (n := 64) (r := 14) (by simp [xEffect,Effect.components])).trans r141
  obtain ⟨n0,run0⟩ := state.execution
  refine ⟨12+n3,u,(run1.trans run2).trans run3,?_,tracked⟩
  refine ⟨st3,⟨n0+8+4+n3,((run0.trans run1).trans run2).trans run3⟩,ip3,
    (regs3 .rbx (by simp)).trans (bx2.trans state.output),value3,y3,z3,?_,
    (regs3 .r14 (by simp)).trans r142,
    (regs3 .r15 (by simp)).trans (regs2.1.trans addr1032)⟩
  rw [regs3 .rbp (by simp),bp2]
  exact state.choice

theorem x_product [Bindings] {s t : RamState} {boundary : ReturnBoundary} {point : Projective}
    (pre : CalleePre s boundary 0x10e6f0 32 65 3352) (state : Selected s t boundary point) :
    ∃ u, XProduct s u boundary point := by
  obtain ⟨_,u,_,result,_⟩ := x_product_tracked (atStep := fun _ _ => True) pre state (fun _ _ _ c _ _ _ _ _ _ _ nested left right => by
    obtain ⟨u,result,value⟩ := field_mul_correct nested left right
    obtain ⟨count,steps⟩ := result.execution
    exact ⟨count,u,steps,result,value,trivial⟩)
  exact ⟨u,result⟩

end P256.Proofs.PublicPoint.Normalize.Coordinates
