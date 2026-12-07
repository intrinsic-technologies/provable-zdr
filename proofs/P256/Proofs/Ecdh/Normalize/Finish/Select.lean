import P256.Proofs.Ecdh.Normalize.SelectAfter
import P256.Proofs.Ecdh.Normalize.Finish.State
import P256.Proofs.Ecdh.Normalize.Finish.SelectSetup
import P256.Proofs.PublicPoint.Normalize.Invert.SelectCall
import P256.Proofs.Projective.Multiply.Machine.Lookup.Select.Correct

set_option autoImplicit false

namespace P256.Proofs.Ecdh.Normalize.Finish

open P256.Spec P256.Spec.Program P256.Spec.Operations Standards.SECG.ECC Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program Program.ScalarFrame Program.FieldCall

def firstSite : BinaryCallSite 3464 2056 0x114380 128 where
  codeOffset := 0x4c5
  disp := 0x13eb6
  codeBound := by decide
  bytes := by decide +kernel
  target := by decide
  entryLow := by decide
  entryProgram := inProgram_of_textOffset 0x14380 (by decide)
  layout := ⟨2064,1808,1976,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  stack := rfl
  outputSaved := by decide
  rightOffset := 1040
  rightAbove := by decide
  rightEnd := by decide
  rightApart := by decide

def secondSite : BinaryCallSite 3464 2056 0x114380 128 where
  codeOffset := 0x4e1
  disp := 0x13e9a
  codeBound := by decide
  bytes := by decide +kernel
  target := by decide
  entryLow := by decide
  entryProgram := inProgram_of_textOffset 0x14380 (by decide)
  layout := ⟨2064,1776,1944,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  stack := rfl
  outputSaved := by decide
  rightOffset := 1008
  rightAbove := by decide
  rightEnd := by decide
  rightApart := by decide

structure XSelected [Bindings] (s t : RamState) (boundary : ReturnBoundary)
    (point : Projective) : Prop extends FrameState s t 32 3464 2056 where
  execution : ∃ fuel, Advances boundary fuel s t
  rip : t.RIP = 0x1004ca
  output : t.regValue .rbx = s.regValue .rdi
  x : Field.MontgomeryAt t (stackPtr s - 1976)
    (if decide (point.z ≠ 0) then point.x * Curve.inverse domain.p point.z % domain.p else 0)
  y : Field.MontgomeryAt t (stackPtr s - 1008)
    (point.y * Curve.inverse domain.p point.z % domain.p)
  zeroY : Field.MontgomeryAt t (stackPtr s - 1776) 0
  choice : (t.regValue .rbp).setWidth 8 = if point.z = 0 then 0 else 1

theorem select_x_with [Bindings] {s t : RamState} {boundary : ReturnBoundary} {point : Projective}
    (pre : CalleePre s boundary 0x100000 32 32 3464)
    (state : Prepared s t boundary point)
    {atReturn : Nat → RamState → Prop} (invoke : SelectAfter s t boundary 3 firstSite atReturn) : ∃ k u, Advances boundary k t u ∧ atReturn k u ∧ XSelected s u boundary point := by
  let n : Nat := 3
  obtain ⟨v,run,ready,_,effect,_⟩ := select_first_setup_checked boundary pre.outerBoundary _ (_root_.Crypto.BlockRow.ignore selectFirstRows).checked t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0x4bb selectFirstBytes
      (by decide) (by decide +kernel)) state.rip
  have memory := effect.agrees.external (by simp [selectFirstEffect, Effect.components, Component.Covers])
  have frame := state.toFrameState.after_registers ready effect.agrees
    (by simp [selectFirstEffect, Effect.components, Component.Covers])
    (by simp [selectFirstEffect, Effect.components])
  have values := effect.writes
  simp only [selectFirstEffect, Write.AllHold] at values
  have flag := select_flag state.choice values.2.2
  have choice : (v.regValue .rcx).setWidth 8 = if decide (point.z ≠ 0) then 1 else 0 := by
    by_cases hz : point.z = 0 <;> simpa [hz] using flag
  obtain ⟨m,u,called,result,tracked⟩ := invoke (select := decide (point.z ≠ 0)) v run frame
    effect.rip (values.2.1.trans state.rax)
    ((effect.agrees.read (n := 64) (r := 2) (by simp [selectFirstEffect, Effect.components])).trans state.rdx)
    (values.1.trans (scalar_stack_address state.rsp (by decide) (by decide)))
    (state.zeroX.of_bytes_eq (by intro i hi; rw [memory]; rfl))
    (state.x.of_bytes_eq (by intro i hi; rw [memory]; rfl)) choice
  have finished := result.toFrameState
  have rip := result.rip
  have saved := result.registers
  have bytes := result.bytes
  have value := result.value
  refine ⟨n+m,u,run.trans called,tracked,finished,?_,rip,?_,value,?_,?_,?_⟩
  · obtain ⟨fuel,previous⟩ := state.execution
    exact ⟨fuel+n+m,(previous.trans run).trans called⟩
  · exact (saved .rbx (by simp)).trans
      ((effect.agrees.read (n := 64) (r := 3) (by simp [selectFirstEffect, Effect.components])).trans state.output)
  · apply state.y.of_bytes_eq
    intro i hi
    exact (bytes 1008 32 (by decide) (by decide) (Or.inl (by decide)) i hi).trans
      (by rw [memory]; rfl)
  · apply state.zeroY.of_bytes_eq
    intro i hi
    exact (bytes 1776 32 (by decide) (by decide) (Or.inl (by decide)) i hi).trans
      (by rw [memory]; rfl)
  · exact (congrArg (BitVec.setWidth 8) ((saved .rbp (by simp)).trans
      (effect.agrees.read (n := 64) (r := 5) (by simp [selectFirstEffect, Effect.components])))).trans state.choice

theorem select_x [Bindings] {s t : RamState} {boundary : ReturnBoundary} {point : Projective}
    (pre : CalleePre s boundary 0x100000 32 32 3464)
    (state : Prepared s t boundary point) : ∃ u, XSelected s u boundary point := by
  obtain ⟨_,u,_,_,result⟩ := select_x_with (atReturn := fun _ _ => True) pre state
    (selectAfterRaw (t := t) (count := 3) (site := firstSite) pre)
  exact ⟨u,result⟩
theorem select_y_with [Bindings] {s t : RamState} {boundary : ReturnBoundary} {point : Projective}
    (pre : CalleePre s boundary 0x100000 32 32 3464)
    (state : XSelected s t boundary point)
    {atReturn : Nat → RamState → Prop} (invoke : SelectAfter s t boundary 4 secondSite atReturn) :
    ∃ k u, Advances boundary k t u ∧ atReturn k u ∧ Selected s u boundary
      (if decide (point.z ≠ 0) then point.x * Curve.inverse domain.p point.z % domain.p else 0) := by
  let n : Nat := 4
  obtain ⟨v,run,ready,_,effect,_⟩ := select_second_setup_checked boundary pre.outerBoundary _ (_root_.Crypto.BlockRow.ignore selectSecondRows).checked t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0x4ca selectSecondBytes
      (by decide) (by decide +kernel)) state.rip
  have memory := effect.agrees.external (by simp [selectSecondEffect, Effect.components, Component.Covers])
  have frame := state.toFrameState.after_registers ready effect.agrees
    (by simp [selectSecondEffect, Effect.components, Component.Covers])
    (by simp [selectSecondEffect, Effect.components])
  have values := effect.writes
  simp only [selectSecondEffect, Write.AllHold] at values
  have flag := select_flag state.choice values.2.2.2
  have choice : (v.regValue .rcx).setWidth 8 = if decide (point.z ≠ 0) then 1 else 0 := by
    by_cases hz : point.z = 0 <;> simpa [hz] using flag
  obtain ⟨m,u,called,result,tracked⟩ := invoke (select := decide (point.z ≠ 0)) v run frame
    effect.rip
    (values.1.trans (scalar_stack_address state.rsp (by decide) (by decide)))
    (values.2.1.trans (scalar_stack_address state.rsp (by decide) (by decide)))
    (values.2.2.1.trans (scalar_stack_address state.rsp (by decide) (by decide)))
    (state.zeroY.of_bytes_eq (by intro i hi; rw [memory]; rfl))
    (state.y.of_bytes_eq (by intro i hi; rw [memory]; rfl)) choice
  have finished := result.toFrameState
  have rip := result.rip
  have saved := result.registers
  have bytes := result.bytes
  refine ⟨n+m,u,run.trans called,tracked,finished,?_,rip,?_,?_⟩
  · obtain ⟨fuel,previous⟩ := state.execution
    exact ⟨fuel+n+m,(previous.trans run).trans called⟩
  · exact (saved .rbx (by simp)).trans
      ((effect.agrees.read (n := 64) (r := 3) (by simp [selectSecondEffect, Effect.components])).trans state.output)
  · apply state.x.of_bytes_eq
    intro i hi
    exact (bytes 1976 32 (by decide) (by decide) (Or.inr (by decide)) i hi).trans
      (by rw [memory]; rfl)

theorem select_y [Bindings] {s t : RamState} {boundary : ReturnBoundary} {point : Projective}
    (pre : CalleePre s boundary 0x100000 32 32 3464)
    (state : XSelected s t boundary point) :
    ∃ u, Selected s u boundary
      (if decide (point.z ≠ 0) then point.x * Curve.inverse domain.p point.z % domain.p else 0) := by
  obtain ⟨_,u,_,_,result⟩ := select_y_with (atReturn := fun _ _ => True) pre state
    (selectAfterRaw (t := t) (count := 4) (site := secondSite) pre)
  exact ⟨u,result⟩
theorem select [Bindings] {s t : RamState} {boundary : ReturnBoundary} {point : Projective}
    (pre : CalleePre s boundary 0x100000 32 32 3464)
    (state : Prepared s t boundary point) :
    ∃ u, Selected s u boundary
      (if decide (point.z ≠ 0) then point.x * Curve.inverse domain.p point.z % domain.p else 0) := by
  obtain ⟨u, selected⟩ := select_x pre state
  exact select_y pre selected

theorem selected_xBytes (point : Projective) :
    Encoding.natToOctets 32
      (if decide (point.z ≠ 0) then point.x * Curve.inverse domain.p point.z % domain.p else 0) =
      P256.Spec.Points.xBytes point.toAffine := by
  by_cases hz : point.z = 0 <;> simp [Projective.toAffine, P256.Spec.Points.xBytes, hz]

end P256.Proofs.Ecdh.Normalize.Finish
