import P256.Proofs.Sec1.Affine.Uncompressed.Output.State
import P256.Proofs.Sec1.Affine.Uncompressed.Output.SelectSetup
import P256.Proofs.PublicPoint.Normalize.Invert.SelectCall
import P256.Proofs.Projective.Multiply.Machine.Lookup.Select.Correct

set_option autoImplicit false

namespace P256.Proofs.Sec1.Affine.Uncompressed.Output

open P256.Spec P256.Spec.Program P256.Spec.Operations Standards.SECG.ECC Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program Program.ScalarFrame Program.FieldCall

def firstSite : BinaryCallSite 3360 760 0x114380 128 where
  codeOffset := 0x10ca4
  disp := 0x36d7
  codeBound := by decide
  bytes := by decide +kernel
  target := by decide
  entryLow := by decide
  entryProgram := inProgram_of_textOffset 0x14380 (by decide)
  layout := ⟨768,592,664,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  stack := rfl
  outputSaved := by decide
  rightOffset := 744
  rightAbove := by decide
  rightEnd := by decide
  rightApart := by decide

def secondSite : BinaryCallSite 3360 760 0x114380 128 where
  codeOffset := 0x10cbe
  disp := 0x36bd
  codeBound := by decide
  bytes := by decide +kernel
  target := by decide
  entryLow := by decide
  entryProgram := inProgram_of_textOffset 0x14380 (by decide)
  layout := ⟨768,560,632,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  stack := rfl
  outputSaved := by decide
  rightOffset := 712
  rightAbove := by decide
  rightEnd := by decide
  rightApart := by decide

/-- Arguments immediately before either output field selection. The equality
of the low byte of RCX is precisely the field routine's control condition. -/
structure SelectArgs (s a : RamState) (site : BinaryCallSite 3360 760 0x114380 128)
    (take : Bool) (value : Nat) : Prop where
  ip : a.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset
  left : a.regValue .rsi = stackPtr s-BitVec.ofNat 64 site.layout.inputOffset
  right : a.regValue .rdx = stackPtr s-BitVec.ofNat 64 site.rightOffset
  dest : a.regValue .rdi = stackPtr s-BitVec.ofNat 64 site.layout.outputOffset
  zero : Field.MontgomeryAt a (stackPtr s-BitVec.ofNat 64 site.layout.inputOffset) 0
  candidate : Field.MontgomeryAt a (stackPtr s-BitVec.ofNat 64 site.rightOffset) value
  choice : (a.regValue .rcx).setWidth 8 = if take then 1 else 0

abbrev AfterSelect [Bindings] (s a : RamState) (site : BinaryCallSite 3360 760 0x114380 128)
    (value : Nat) (post : RamState → Prop) : Prop :=
  ∀ u : RamState, Frame s u → u.RIP = Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+(5 : BitVec 64) →
    Field.MontgomeryAt u (stackPtr s-BitVec.ofNat 64 site.layout.outputOffset) value →
    (∀ r ∈ [Syntax.Reg.rbx,.rbp,.r12,.r13,.r14,.r15], u.regValue r = a.regValue r) →
    (∀ offset len : Nat, offset ≤ 760 → len ≤ offset+8 →
      (offset+32 ≤ site.layout.outputOffset ∨ site.layout.outputOffset+len ≤ offset) → ∀ i < len,
      u.external[stackPtr s-BitVec.ofNat 64 offset+BitVec.ofNat 64 i]? =
        a.external[stackPtr s-BitVec.ofNat 64 offset+BitVec.ofNat 64 i]?) → post u

theorem select_x_args [Bindings] {s t : RamState} {boundary : ReturnBoundary} {bytes : ByteArray}
    (pre : AffineDecodePre s boundary bytes)
    (state : Prepared s t bytes) : ∃ v, Advances boundary 4 t v ∧ Frame s v ∧
      SelectArgs s v firstSite (valid bytes) (canonical (xCoordinate bytes)) ∧
      AfterSelect s v firstSite (if valid bytes then canonical (xCoordinate bytes) else 0)
        (fun u => XSelected s u bytes) := by
  obtain ⟨v,run,ready,_,effect⟩ := select_first_setup_exact boundary pre.outerBoundary t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0x10c95 selectFirstBytes
      (by decide) (by decide +kernel)) state.rip
  have memory := effect.agrees.external (by simp [selectFirstEffect, Effect.components, Component.Covers])
  have frame := state.toFrameState.after_registers ready effect.agrees
    (by simp [selectFirstEffect, Effect.components, Component.Covers])
    (by simp [selectFirstEffect, Effect.components])
  have values := effect.writes
  simp only [selectFirstEffect, Write.AllHold] at values
  have flag := select_flag state.choice values.2.2.2
  have choice : (v.regValue .rcx).setWidth 8 = if valid bytes then 1 else 0 := flag
  refine ⟨v,run,frame,⟨effect.rip,
    (values.2.2.1.trans state.rax),
    (values.2.1.trans (scalar_stack_address state.rsp (by decide) (by decide))),
    (values.1.trans (scalar_stack_address state.rsp (by decide) (by decide))),
    (state.zeroX.of_bytes_eq (by intro i hi; rw [memory]; rfl)),
    (state.x.of_bytes_eq (by intro i hi; rw [memory]; rfl)),choice⟩,?_⟩
  intro u finished rip value saved bytes'
  refine ⟨finished,rip,?_,value,?_,?_,?_,?_,?_⟩
  · exact (saved .rbx (by simp)).trans
      ((effect.agrees.read (n := 64) (r := 3) (by simp [selectFirstEffect, Effect.components])).trans state.output)
  · apply state.y.of_bytes_eq
    intro i hi
    exact (bytes' 712 32 (by decide) (by decide) (Or.inr (by decide)) i hi).trans
      (by rw [memory]; rfl)
  · apply state.zeroY.of_bytes_eq
    intro i hi
    exact (bytes' 560 32 (by decide) (by decide) (Or.inl (by decide)) i hi).trans
      (by rw [memory]; rfl)
  · exact (saved .r14 (by simp)).trans
      ((effect.agrees.read (n := 64) (r := 14) (by simp [selectFirstEffect, Effect.components])).trans state.r14)
  · exact (congrArg (BitVec.setWidth 8) ((saved .rbp (by simp)).trans
      (effect.agrees.read (n := 64) (r := 5) (by simp [selectFirstEffect, Effect.components])))).trans state.choice
  · exact (congrArg (BitVec.setWidth 8) ((saved .r15 (by simp)).trans
      (effect.agrees.read (n := 64) (r := 15) (by simp [selectFirstEffect, Effect.components])))).trans state.infinity

theorem select_x [Bindings] {s t : RamState} {boundary : ReturnBoundary} {bytes : ByteArray}
    (pre : AffineDecodePre s boundary bytes)
    (state : Prepared s t bytes) : ∃ fuel u, Advances boundary fuel t u ∧ XSelected s u bytes := by
  obtain ⟨a,prior,frame,operands,finish⟩ := select_x_args pre state
  obtain ⟨n,u,run,st,ip,value,saved,mem,_⟩ := PublicPoint.Normalize.select_binary_call
    (op := fun x y => if valid bytes then y else x) pre.toCalleePre frame firstSite
    (fun _ hp hc hx hy => Projective.Multiply.Machine.Lookup.Select.field_select_low8_correct hp hx hy
      ((congrArg (BitVec.setWidth 8) hc).trans operands.choice))
    operands.ip operands.left operands.right operands.dest operands.zero operands.candidate
  exact ⟨4+n,u,prior.trans run,finish u st ip value saved mem⟩

theorem select_y_args [Bindings] {s t : RamState} {boundary : ReturnBoundary} {bytes : ByteArray}
    (pre : AffineDecodePre s boundary bytes)
    (state : XSelected s t bytes) :
    ∃ v, Advances boundary 4 t v ∧ Frame s v ∧
      SelectArgs s v secondSite (valid bytes) (canonical (yCoordinate bytes)) ∧
      AfterSelect s v secondSite (if valid bytes then canonical (yCoordinate bytes) else 0)
        (fun u => Selected s u bytes) := by
  obtain ⟨v,run,ready,_,effect⟩ := select_second_setup_exact boundary pre.outerBoundary t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0x10ca9 selectSecondBytes
      (by decide) (by decide +kernel)) state.rip
  have memory := effect.agrees.external (by simp [selectSecondEffect, Effect.components, Component.Covers])
  have frame := state.toFrameState.after_registers ready effect.agrees
    (by simp [selectSecondEffect, Effect.components, Component.Covers])
    (by simp [selectSecondEffect, Effect.components])
  have values := effect.writes
  simp only [selectSecondEffect, Write.AllHold] at values
  have flag := select_flag state.choice values.2.2.2
  have choice : (v.regValue .rcx).setWidth 8 = if valid bytes then 1 else 0 := flag
  refine ⟨v,run,frame,⟨effect.rip,
    (values.1.trans (scalar_stack_address state.rsp (by decide) (by decide))),
    (values.2.2.1.trans state.r14),
    (values.2.1.trans (scalar_stack_address state.rsp (by decide) (by decide))),
    (state.zeroY.of_bytes_eq (by intro i hi; rw [memory]; rfl)),
    (state.y.of_bytes_eq (by intro i hi; rw [memory]; rfl)),choice⟩,?_⟩
  intro u finished rip value saved bytes'
  refine ⟨finished,rip,?_,?_,value,?_,?_⟩
  · exact (saved .rbx (by simp)).trans
      ((effect.agrees.read (n := 64) (r := 3) (by simp [selectSecondEffect, Effect.components])).trans state.output)
  · apply state.x.of_bytes_eq
    intro i hi
    exact (bytes' 664 32 (by decide) (by decide) (Or.inr (by decide)) i hi).trans
      (by rw [memory]; rfl)
  · exact (congrArg (BitVec.setWidth 8) ((saved .rbp (by simp)).trans
      (effect.agrees.read (n := 64) (r := 5) (by simp [selectSecondEffect, Effect.components])))).trans state.choice
  · exact (congrArg (BitVec.setWidth 8) ((saved .r15 (by simp)).trans
      (effect.agrees.read (n := 64) (r := 15) (by simp [selectSecondEffect, Effect.components])))).trans state.infinity

theorem select_y [Bindings] {s t : RamState} {boundary : ReturnBoundary} {bytes : ByteArray}
    (pre : AffineDecodePre s boundary bytes)
    (state : XSelected s t bytes) :
    ∃ fuel u, Advances boundary fuel t u ∧ Selected s u bytes := by
  obtain ⟨a,prior,frame,operands,finish⟩ := select_y_args pre state
  obtain ⟨n,u,run,st,ip,value,saved,mem,_⟩ := PublicPoint.Normalize.select_binary_call
    (op := fun x y => if valid bytes then y else x) pre.toCalleePre frame secondSite
    (fun _ hp hc hx hy => Projective.Multiply.Machine.Lookup.Select.field_select_low8_correct hp hx hy
      ((congrArg (BitVec.setWidth 8) hc).trans operands.choice))
    operands.ip operands.left operands.right operands.dest operands.zero operands.candidate
  exact ⟨4+n,u,prior.trans run,finish u st ip value saved mem⟩

end P256.Proofs.Sec1.Affine.Uncompressed.Output
