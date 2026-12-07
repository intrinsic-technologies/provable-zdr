import P256.Proofs.Projective.Add.Frame.Epilogue

set_option autoImplicit false


namespace P256.Proofs.Projective.Add

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Field
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem epilogueFirst [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    (pre : CalleePre s boundary 0x1051f0 96 96 920) (state : FrameState s t 96 920 632) (rip : t.RIP = 0x105d6d) :
    ∃ v, Advances boundary 1 t v ∧ stackPtr v = stackPtr s - 48 := by
  obtain ⟨v, step, ready, effect⟩ :=
    (add_r64_imm32_effect_step 0x105d6d 0x48 0xc4 584
      (by constructor <;> decide) (by decide) (by decide)).advances
      (readyToStep state.machine state.bindingsSupported)
      (programText_slice (programLoaded_codeIn state.loaded) 0x5d6d
        [0x48, 0x81, 0xc4, 0x48, 0x02, 0, 0] (by decide) (by decide +kernel)) rip
      (boundary_ne_program pre.outerBoundary (inProgram_of_textOffset 0x5d74 (by decide)))
  change (addR64Imm32Effect 0x105d6d 4 584 t).Holds t v at effect
  have inc : stackPtr v = stackPtr t + 584 := effect.writes
  refine ⟨v,step,?_⟩
  rw [inc,state.rsp]
  simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem epilogueTimed [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    (pre : CalleePre s boundary 0x1051f0 96 96 920)
    (state : FrameState s t 96 920 632) (rip : t.RIP = 0x105d6d)
    (execution : ∃ fuel, Advances boundary fuel s t) :
    ∃ u, Advances boundary 8 t u ∧ CalleeResult s u boundary 96 920 ∧ u.external = t.external := by
  obtain ⟨u, run, ready, frame, rip', rsp', regs⟩ := epilogue_correct pre state rip
  have memory : u.external = t.external :=
    frame.external (by simp [epilogueComponents, restoreComponents, Component.Covers])
  refine ⟨u, run, ⟨?_, rip', rsp',
    bindingsSupported_of_ready_agrees state.bindingsSupported ready frame,
    supportedMachine_of_ready_agrees state.machine ready frame,
    regs, frame.directionFlagClear (by component_not_mem) state.directionFlag,
    (frame.mxcsr (by component_not_mem)).trans state.mxcsr,
    (frame.fcw (by component_not_mem)).trans state.fp87,
    ?_, ?_, fun a ha => frame.grow a (state.allocated a ha)⟩, memory⟩
  · obtain ⟨fuel, execution⟩ := execution
    exact ⟨fuel + 8, execution.trans run⟩
  · intro a ha
    rw [memory]
    exact state.frame a ha
  · intro a b hb
    rw [memory]
    exact state.loaded a b hb

end P256.Proofs.Projective.Add
