import Crypto.Compat.FrameMemory
import P256.Proofs.SecretKeyWrapper.Copy.Result

set_option autoImplicit false

namespace P256.Proofs.SecretKeyWrapper

open P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem copy_correct_exact [Bindings] {boundary : ReturnBoundary} {input : ByteArray} {s : RamState}
    (ready : ReadyToStep s) (loaded : ProgramLoaded s) (outside : ¬ InProgram boundary.rip)
    (pre : CopyPre input s) : ∃ t, Advances boundary 14 s t ∧ CopyResult boundary input s t := by
  obtain ⟨t, ht, rt, _, he, _⟩ := Copy.run_checked boundary outside input _
    (_root_.Crypto.BlockRow.ignore Copy.runRows).checked s ready
    (programText_slice (programLoaded_codeIn loaded) 0x1a60 Copy.bytes
      (by decide +kernel) (by decide +kernel)) pre
  have hf := Copy.frame he
  refine ⟨t, ht, ⟨⟨14, ht⟩, rt, ?_, he.rip, ?_, hf, Copy.hasBytes pre he, hf.grow⟩⟩
  · intro a b hb
    rw [Crypto.Compat.ram_byte_of_agrees hf]
    · exact loaded a b hb
    · intro c hc ha
      simp only [copyComponents, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      all_goals try exact ha.elim
      obtain ⟨i, hi, rfl⟩ := ha
      exact pre.avoids _ (pre.contains hi) (.inl ⟨b, hb⟩)
  · exact hf.read (n := 64) (r := 4) (by simp [copyComponents])

theorem copy_correct [Bindings] {boundary : ReturnBoundary} {input : ByteArray} {s : RamState}
    (ready : ReadyToStep s) (loaded : ProgramLoaded s) (outside : ¬ InProgram boundary.rip)
    (pre : CopyPre input s) : ∃ t, CopyResult boundary input s t := by
  obtain ⟨t, _, result⟩ := copy_correct_exact ready loaded outside pre
  exact ⟨t, result⟩

end P256.Proofs.SecretKeyWrapper
