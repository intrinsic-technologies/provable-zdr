import P256.Proofs.Ecdh.Normalize.Finish.Prepare.Setup
import P256.Proofs.Ecdh.Normalize.Finish.Prepare.Memory

set_option autoImplicit false

namespace P256.Proofs.Ecdh.Normalize.Finish

open P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program Program.ScalarFrame

theorem copy_setup_correct_exact [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    (pre : CalleePre s boundary 0x100000 32 32 3464)
    (state : FrameState s t 32 3464 2056) (rip : t.RIP = 0x100483) :
    ∃ u, Advances boundary 4 t u ∧ FrameState s u 32 3464 2056 ∧
      (copySetupEffect t).Holds t u := by
  obtain ⟨u,run,ready,_,effect,_⟩ := copy_setup_checked boundary pre.outerBoundary _ (_root_.Crypto.BlockRow.ignore copySetupRows).checked t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0x483 copySetupBytes
      (by decide) (by decide +kernel)) rip
  refine ⟨u,run,state.after_registers ready effect.agrees ?_ ?_,effect⟩
  · simp [copySetupEffect,Effect.components,Component.Covers]
  · simp [copySetupEffect,Effect.components]

theorem constant_setup_correct_exact [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    (pre : CalleePre s boundary 0x100000 32 32 3464)
    (state : FrameState s t 32 3464 2056) (rip : t.RIP = 0x100499) :
    ∃ u, Advances boundary 5 t u ∧ FrameState s u 32 3464 2056 ∧
      (constantSetupEffect t).Holds t u := by
  have cp : ConstantSetupPre t := ⟨rip, local_byte_writable pre state (by decide),
    fun off len hb => stack_code (frameOffset := 2056) pre state (by decide) (by decide) hb⟩
  obtain ⟨u,run,ready,_,effect,_⟩ := constant_setup_checked boundary pre.outerBoundary _ (_root_.Crypto.BlockRow.ignore constantSetupRows).checked t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0x499 constantSetupBytes
      (by decide) (by decide +kernel)) cp
  refine ⟨u,run,state.after_effect (frameOffset := 2056) pre (by decide) ready effect.agrees ?_ ?_,effect⟩
  · intro c hc a ha
    simp only [constantSetupEffect, Effect.components, List.map_cons, List.map_nil,
      Write.component, Operand.component, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with (rfl|rfl|rfl|rfl|rfl)|rfl
    all_goals try exact ha.elim
    exact ⟨workRegion s 3464, by simp, local_work pre state (by decide) ha⟩
  · simp [constantSetupEffect,Effect.components]

end P256.Proofs.Ecdh.Normalize.Finish
