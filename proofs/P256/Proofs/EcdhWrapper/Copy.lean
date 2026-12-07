import Crypto.Compat.FrameMemory
import P256.Proofs.EcdhWrapper.Copy.Result

set_option autoImplicit false

namespace P256.Proofs.EcdhWrapper

open P256.Spec.Program.Routines P256.Proofs.Program
open P256.Proofs.EcdhWrapper.Copy
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem copy_correct_checked [Bindings] {boundary : ReturnBoundary} {input : ByteArray} {s : RamState}
    (ready : ReadyToStep s) (loaded : ProgramLoaded s) (outside : ¬ InProgram boundary.rip)
    (pre : CopyPre input s .rax 0x10683d)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode Copy.runRows) :
    ∃ t, Advances boundary 14 s t ∧ _root_.Crypto.StoreTrace decode boundary s 14
      (_root_.Crypto.WritesByte (Copy.effect s).writes) ∧ CopyResult boundary input s t 0x10687d := by
  obtain ⟨t, ht, rt, _, he, trace⟩ := Copy.run_checked boundary outside input decode registered s ready
    (programText_slice (programLoaded_codeIn loaded) 0x683d Copy.bytes
      (by decide +kernel) (by decide +kernel)) pre
  have hf := Copy.frame he
  refine ⟨t, ht, trace, ⟨⟨14, ht⟩, rt, ?_, he.rip, ?_, hf, Copy.hasBytes pre he, hf.grow⟩⟩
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
    (pre : CopyPre input s .rax 0x10683d) : ∃ t, CopyResult boundary input s t 0x10687d := by
  obtain ⟨t, _, _, copied⟩ := copy_correct_checked ready loaded outside pre _
    (_root_.Crypto.BlockRow.ignore Copy.runRows).checked
  exact ⟨t, copied⟩

end P256.Proofs.EcdhWrapper
