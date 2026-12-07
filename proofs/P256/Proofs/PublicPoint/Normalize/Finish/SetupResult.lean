import P256.Proofs.PublicPoint.Normalize.Finish.Setup
import P256.Proofs.PublicPoint.Normalize.Finish.Memory

set_option autoImplicit false

namespace P256.Proofs.PublicPoint.Normalize.Finish

open P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program Program.ScalarFrame

theorem copy_setup_correct_counted [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    (pre : CalleePre s boundary 0x10e6f0 32 65 3352)
    (state : FrameState s t 65 3352 1944) (rip : t.RIP = 0x10ea81) :
    ∃ u, Advances boundary 4 t u ∧ FrameState s u 65 3352 1944 ∧
      (copySetupEffect t).Holds t u := by
  obtain ⟨u,run,ready,_,effect,_⟩ := copy_setup_checked boundary pre.outerBoundary _
    (_root_.Crypto.BlockRow.ignore coordinateSetupRows).checked t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0xea81 copySetupBytes
      (by decide) (by decide +kernel)) rip
  refine ⟨u,run,state.after_registers ready effect.agrees ?_ ?_,effect⟩
  · simp [copySetupEffect,Effect.components,Component.Covers]
  · simp [copySetupEffect,Effect.components]

theorem constant_setup_correct_counted [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    (pre : CalleePre s boundary 0x10e6f0 32 65 3352)
    (state : FrameState s t 65 3352 1944) (rip : t.RIP = 0x10ea97) :
    ∃ u, Advances boundary 5 t u ∧ FrameState s u 65 3352 1944 ∧
      (constantSetupEffect t).Holds t u := by
  have cp : ConstantSetupPre t := ⟨rip, local_byte_writable pre state (by decide),
    fun off len hb => stack_code (frameOffset := 1944) pre state (by decide) (by decide) hb⟩
  obtain ⟨u,run,ready,_,effect,_⟩ := constant_setup_checked boundary pre.outerBoundary _
    (_root_.Crypto.BlockRow.ignore identitySetupRows).checked t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0xea97 constantSetupBytes
      (by decide) (by decide +kernel)) cp
  refine ⟨u,run,state.after_effect (frameOffset := 1944) pre (by decide) ready effect.agrees ?_ ?_,effect⟩
  · intro c hc a ha
    simp only [constantSetupEffect, Effect.components, List.map_cons, List.map_nil,
      Write.component, Operand.component, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with (rfl|rfl|rfl|rfl|rfl)|rfl
    all_goals try exact ha.elim
    exact ⟨workRegion s 3352, by simp, local_work pre state (by decide) ha⟩
  · simp [constantSetupEffect,Effect.components]

end P256.Proofs.PublicPoint.Normalize.Finish
