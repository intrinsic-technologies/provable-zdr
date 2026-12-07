import P256.Proofs.PublicPoint.Normalize.Invert.SelectFacts
import P256.Proofs.PublicPoint.Normalize.Invert.SelectCall
import P256.Proofs.Projective.Multiply.Machine.Lookup.Select.Correct

set_option autoImplicit false
namespace P256.Proofs.PublicPoint.Normalize
open P256.Spec P256.Spec.Program P256.Spec.Operations Standards.SECG.ECC Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program Program.ScalarFrame Program.FieldCall

def selectSite : BinaryCallSite 3352 1944 0x114380 128 where
  codeOffset := 0xe9a8
  disp := 0x59d3
  codeBound := by decide
  bytes := by decide +kernel
  target := by decide
  entryLow := by decide
  entryProgram := inProgram_of_textOffset 0x14380 (by decide)
  layout := ⟨1952,1944,1712,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  stack := rfl
  outputSaved := by decide
  rightOffset := 1784
  rightAbove := by decide
  rightEnd := by decide
  rightApart := by decide

theorem select_inverse_tracked [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {point : Projective} (pre : CalleePre s boundary 0x10e6f0 32 65 3352)
    (state : Inverted s t boundary point) {atStep : Nat → RamState → Prop}
    (routine : ∀ v, Advances boundary 10 t v → stackPtr v = stackPtr s-1944 →
      (v.regValue .rcx).setWidth 8 = (if decide (point.z ≠ 0) then 1 else 0) →
      BinaryContinuation s v boundary selectSite 0 (Curve.inverse domain.p point.z)
        (fun x y => if decide (point.z ≠ 0) then y else x) (fun n u => atStep (10+n) u)) :
    ∃ fuel u, Advances boundary fuel t u ∧ Selected s u boundary point ∧ atStep fuel u := by
  obtain ⟨v,run,ready,_,effect,_⟩ := select_setup_block_checked boundary pre.outerBoundary _
    (_root_.Crypto.BlockRow.ignore selectInverseSetupRows).checked t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0xe96b selectSetupBytes
      (by decide) (by decide +kernel)) (select_setup_pre pre state)
  have frame := select_setup_frame pre state.toFrameState ready effect
  have sp : stackPtr v = stackPtr t := effect.agrees.read (n := 64) (r := 4)
    (by simp [selectSetupEffect,Effect.components])
  have values := effect.writes
  simp only [selectSetupEffect,Write.AllHold] at values
  have zero := select_setup_zero pre frame sp effect
  have original : ProjectiveAt v (stackPtr s-1880) point := by
    apply state.projective.of_bytes_eq
    have hb := select_setup_bytes (offset := 64) (len := 96) effect
      (by
        intro k hk
        have hk' : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
        rcases hk' with rfl | rfl | rfl | rfl <;> unfold OffsetsApart <;> decide) (by decide)
    rw [scalar_stack_address (frameOffset := 1944) (offset := 64) state.rsp (by decide) (by decide)] at hb
    exact hb
  have inverse : Field.MontgomeryAt v (stackPtr s-1784) (Curve.inverse domain.p point.z) := by
    apply state.inverse.of_bytes_eq
    have hb := select_setup_bytes (offset := 160) (len := 32) effect
      (by
        intro k hk
        have hk' : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
        rcases hk' with rfl | rfl | rfl | rfl <;> unfold OffsetsApart <;> decide) (by decide)
    rw [scalar_stack_address (frameOffset := 1944) (offset := 160) state.rsp (by decide) (by decide)] at hb
    exact hb
  have flag := select_setup_choice effect (show t.external[stackPtr t+192]? =
      some (if point.z=0 then 0 else 1) by
    exact (congrArg (fun a => t.external[a]?)
      (show stackPtr t+192 = stackPtr s-1752 from
        scalar_stack_address (frameOffset := 1944) (offset := 192) state.rsp (by decide) (by decide))).trans state.choice)
  have choice : (v.regValue .rcx).setWidth 8 = if decide (point.z ≠ 0) then 1 else 0 := by
    by_cases hz : point.z = 0 <;> simpa [hz] using flag.2
  have savedFlag : (v.regValue .rbp).setWidth 8 = if point.z=0 then 0 else 1 := by
    by_cases hz : point.z = 0 <;> simpa [hz] using flag.1
  have input : v.regValue .rsi = stackPtr s - 1944 := by
    exact values.2.2.2.2.2.2.1.trans ((BitVec.add_zero (stackPtr t)).trans state.rsp)
  have right : v.regValue .rdx = stackPtr s-1784 := values.2.2.2.2.2.2.2.2.1.trans state.r15
  have output : v.regValue .rdi = stackPtr s-1712 :=
    values.2.2.2.2.2.2.2.1.trans (scalar_stack_address (frameOffset := 1944) state.rsp (by decide) (by decide))
  obtain ⟨m,u,called,mark,finished,rip,value,saved,bytes,_⟩ := binary_call_tracked
    (op := fun x y => if decide (point.z ≠ 0) then y else x)
    pre frame selectSite
    (routine v run frame.rsp choice)
    effect.rip input right output (state.rsp ▸ zero) inverse
  refine ⟨10+m,u,run.trans called,?_,mark⟩
  refine ⟨finished,?_,rip,?_,?_,?_,?_,?_⟩
  · obtain ⟨fuel,previous⟩ := state.execution
    exact ⟨fuel+10+m,(previous.trans run).trans called⟩
  · exact (saved .rbx (by simp)).trans
      ((effect.agrees.read (n := 64) (r := 3) (by simp [selectSetupEffect,Effect.components])).trans state.output)
  · apply original.of_bytes_eq
    intro i hi
    exact bytes 1880 96 (by decide) (by decide) (Or.inr (by decide)) i hi
  · have he : (if decide (point.z ≠ 0) then Curve.inverse domain.p point.z else 0) =
        Curve.inverse domain.p point.z := by
      by_cases hz : point.z=0
      · simp [hz,Projective.Algebra.inverse_zero]
      · simp [hz]
    exact he ▸ value
  · exact (congrArg (BitVec.setWidth 8) (saved .rbp (by simp))).trans savedFlag
  · exact (saved .r14 (by simp)).trans
      (values.2.2.2.2.2.1.trans (scalar_stack_address (frameOffset := 1944) state.rsp (by decide) (by decide)))

theorem select_inverse [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {point : Projective} (pre : CalleePre s boundary 0x10e6f0 32 65 3352)
    (state : Inverted s t boundary point) : ∃ u, Selected s u boundary point := by
  obtain ⟨_,u,_,result,_⟩ := select_inverse_tracked (atStep := fun _ _ => True) pre state (by
    intro v _ _ choice c _ _ _ _ _ _ rcx valid left right
    obtain ⟨u,result,value⟩ := Projective.Multiply.Machine.Lookup.Select.field_select_low8_correct valid left right
      ((congrArg (BitVec.setWidth 8) rcx).trans choice)
    obtain ⟨count,steps⟩ := result.execution
    exact ⟨count,u,steps,result,value,trivial⟩)
  exact ⟨u,result⟩

end P256.Proofs.PublicPoint.Normalize
