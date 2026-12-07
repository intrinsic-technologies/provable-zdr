import P256.Proofs.PublicPoint.Normalize.Finish.Selected
import P256.Proofs.Projective.Add.Frame.RestoreExact

set_option autoImplicit false

namespace P256.Proofs.PublicPoint.Normalize.Finish

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines
open P256.Spec.Operations Standards.SECG.ECC
open Prelude X86 X86.Machine X86.UserProcess X86Proofs Program Program.ScalarFrame Field
open P256.Proofs.Projective.Add (restore_registers_of_saved_exact restoreComponents)

/-- `finish_selected` with its exact step count and the two intermediate
states used to pair the epilogue: after `add rsp` (before the six pops) and at
the final RET. -/
theorem tail_exact [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {point : Projective} (pre : CalleePre s boundary 0x10e6f0 32 65 3352)
    (state : Selected s t boundary point) :
    (∃ a, Advances boundary 6 t a ∧ a.RIP = 0x10eaf6 ∧ stackPtr a = stackPtr s - 1944) ∧
    (∃ q, Advances boundary 8 t q ∧ q.RIP = 0x10eb00 ∧ stackPtr q = stackPtr s - 48) ∧
    (∃ z, Advances boundary 14 t z ∧ z.RIP = 0x10eb0a ∧ stackPtr z = stackPtr s ∧
      stackTop z = (returnBoundary s).rip) ∧
    ∃ u, Advances boundary 15 t u ∧ CalleeResult s u boundary 65 3352 ∧
      Sec1.AffineAt u (s.regValue .rdi) point.toAffine := by
  have choice : (t.regValue .rbp).setWidth 8 = if decide (point.z ≠ 0) then 1 else 0 := by
    rw [state.choice]
    by_cases hz : point.z=0 <;> simp [hz]
  have tag : t.external[stackPtr s-1616]? = some 0 := by
    simpa only [frameBase,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd] using state.tag
  obtain ⟨a,runA,frameA,ripA,xA,yA,tagA⟩ := tag_output pre state.toFrameState state.rip
    state.output tag choice state.x state.y
  -- mov rax, rbx
  obtain ⟨b, runB, readyB, effectB⟩ :=
    (mov_r64_r64_effect_step 0x10eaf6 0x48 0xd8 (by simp [RexWPrefix]) rfl).advances
      (readyToStep frameA.machine frameA.bindingsSupported)
      (programText_slice (programLoaded_codeIn frameA.loaded) 0xeaf6
        [0x48, 0x89, 0xd8] (by decide) (by decide +kernel)) ripA
      (boundary_ne_program pre.outerBoundary (inProgram_of_textOffset 0xeaf9 (by decide)))
  change (movR64R64Effect 0x10eaf6 0 3 a).Holds a b at effectB
  have frameB := frameA.after_registers readyB effectB.agrees (by simp [Component.Covers]) (by simp)
  have memB : b.external = a.external := effectB.agrees.external (by simp [Component.Covers])
  -- add rsp, 1896
  obtain ⟨c, runC, readyC, effectC⟩ :=
    (add_r64_imm32_effect_step 0x10eaf9 0x48 0xc4 1896
      (by constructor <;> decide) (by decide) (by decide)).advances
      (readyToStep frameB.machine frameB.bindingsSupported)
      (programText_slice (programLoaded_codeIn frameB.loaded) 0xeaf9
        [0x48, 0x81, 0xc4, 0x68, 0x07, 0, 0] (by decide) (by decide +kernel)) effectB.rip
      (boundary_ne_program pre.outerBoundary (inProgram_of_textOffset 0xeb00 (by decide)))
  change (addR64Imm32Effect 0x10eaf9 4 1896 b).Holds b c at effectC
  have memC : c.external = b.external := effectC.agrees.external (by simp [Component.Covers])
  have restore : FrameState s c 65 3352 48 := by
    refine ⟨bindingsSupported_of_ready_agrees frameB.bindingsSupported readyC effectC.agrees,
      supportedMachine_of_ready_agrees frameB.machine readyC effectC.agrees, ?_,
      effectC.agrees.directionFlagClear (by component_not_mem) frameB.directionFlag,
      fun x hx => effectC.agrees.grow x (frameB.allocated x hx), ?_, ?_, ?_, ?_,
      (effectC.agrees.mxcsr (by component_not_mem)).trans frameB.mxcsr,
      (effectC.agrees.fcw (by component_not_mem)).trans frameB.fp87⟩
    · intro x y hy
      rw [memC]
      exact frameB.loaded x y hy
    · intro x hx
      rw [memC]
      exact frameB.frame x hx
    · have hw : stackPtr c = stackPtr b + 1896 := effectC.writes
      rw [hw, frameB.rsp]
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    · intro item hi
      rw [memC]
      exact frameB.saved item hi
    · change memLoad c.external (stackPtr s) 64 = _
      rw [memC]
      exact frameB.returnAddress
  obtain ⟨⟨z, runZ, ripZ, spZ, topZ⟩, u, runU, readyU, frameU, ripU, rspU, regsU⟩ :=
    restore_registers_of_saved_exact pre (by decide) (readyToStep restore.machine restore.bindingsSupported)
      restore.loaded restore.allocated restore.rsp restore.saved restore.returnAddress (codeOffset := 0xeb00)
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ effectC.rip
  have agrees : AgreesExcept (.flags :: restoreComponents) b u := by
    apply (effectC.agrees.trans frameU).mono
    simp [restoreComponents]
  have memU : u.external = a.external :=
    (agrees.external (by simp [restoreComponents, Component.Covers])).trans memB
  have toB : Advances boundary 7 t b := runA.trans runB
  have toC : Advances boundary 8 t c := toB.trans runC
  refine ⟨⟨a, runA, ripA, frameA.rsp⟩, ⟨c, toC, effectC.rip, restore.rsp⟩,
    ⟨z, toC.trans runZ, ripZ, spZ, topZ⟩, u, toC.trans runU, ?_, ?_⟩
  · refine ⟨?_, ripU, rspU,
      bindingsSupported_of_ready_agrees frameB.bindingsSupported readyU agrees,
      supportedMachine_of_ready_agrees frameB.machine readyU agrees,
      regsU, agrees.directionFlagClear (by component_not_mem) frameB.directionFlag,
      (agrees.mxcsr (by component_not_mem)).trans frameB.mxcsr,
      (agrees.fcw (by component_not_mem)).trans frameB.fp87,
      ?_, ?_, fun x hx => agrees.grow x (frameB.allocated x hx)⟩
    · obtain ⟨fuel, execution⟩ := state.execution
      exact ⟨fuel + 15, execution.trans (toC.trans runU)⟩
    · intro x hx
      rw [memU, ← memB]
      exact frameB.frame x hx
    · intro x y hy
      rw [memU, ← memB]
      exact frameB.loaded x y hy
  · have hx := xA.of_bytes_eq (t := u) (fun _ _ => congrArg (fun m => m[_]?) memU)
    have hy := yA.of_bytes_eq (t := u) (fun _ _ => congrArg (fun m => m[_]?) memU)
    have ht : u.external[s.regValue .rdi+64]? = some (if decide (point.z ≠ 0) then 0 else 1) := by
      rw [memU]; exact tagA
    by_cases hz : point.z=0
    · simp only [Projective.toAffine,hz,ite_true,Sec1.AffineAt] at hx hy ⊢
      exact ⟨hx,hy,by simpa [hz] using ht⟩
    · simp only [Projective.toAffine,hz,ite_false,Sec1.AffineAt] at hx hy ⊢
      exact ⟨hx,hy,by simpa [hz] using ht⟩

end P256.Proofs.PublicPoint.Normalize.Finish
