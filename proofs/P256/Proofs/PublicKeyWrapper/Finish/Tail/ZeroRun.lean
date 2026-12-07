import P256.Proofs.PublicKeyWrapper.Finish.Tail.Memory
import P256.Proofs.PublicKeyWrapper.Finish.Tail.Zero

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Finish.Tail

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program

set_option maxHeartbeats 800000 in
theorem zero_run_exact [Bindings] {initial s : RamState} {input : ByteArray}
    (pre : Pre initial) (state : Copied initial s input)
    (outside : ¬ InProgram (returnBoundary initial).rip) :
    ∃ t, Advances (returnBoundary initial) 12 s t ∧ Copied initial t input 0x102078 := by
  have hp : ZeroPre s := by
    refine ⟨state.rip,?_,?_⟩
    · intro off ho
      apply state.stack_writable pre _ (by decide)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · intro off ho offset len hb
      apply state.stack_code pre _ hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨t,run,ready,_,effect,_⟩ := zeroize_checked (returnBoundary initial) outside _
    (_root_.Crypto.BlockRow.ignore publicZeroRows).checked s
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0x202b zeroBytes
      (by decide) (by decide +kernel)) hp
  have writes : WritesWithin (zeroEffect s).components (tailRegions initial) := by
    intro c hc a ha
    simp only [zeroEffect,Effect.components,List.map_cons,List.map_nil,Write.component_reg,
      Write.component_mem,Nat.reduceDiv,List.append_nil,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact ha.elim
    all_goals refine ⟨workRegion initial,by simp [tailRegions],?_⟩
    all_goals rw [ScalarFrame.scalar_stack_address (frameOffset := 344) state.rsp (by decide) (by decide)] at ha
    all_goals exact work_contains pre.stack (by decide) (by decide) ha
  exact ⟨t,run,state.after_effect pre run ready effect.agrees writes
    (by simp [zeroEffect,Effect.components]) (by simp [zeroEffect,Effect.components]) effect.rip⟩

theorem zero_run [Bindings] {initial s : RamState} {input : ByteArray}
    (pre : Pre initial) (state : Copied initial s input)
    (outside : ¬ InProgram (returnBoundary initial).rip) :
    ∃ t, Copied initial t input 0x102078 := by
  obtain ⟨t,_,post⟩ := zero_run_exact pre state outside
  exact ⟨t,post⟩

end P256.Proofs.PublicKeyWrapper.Finish.Tail
