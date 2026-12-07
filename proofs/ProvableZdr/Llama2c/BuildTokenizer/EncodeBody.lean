import ProvableZdr.Llama2c.BuildTokenizer.EncodeMerge

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.encode

theorem InputLayout.inputWritesWithin (g : InputLayout) : g.writes⊆g.mergeWrites := by
  intro x hx
  rcases List.mem_append.mp hx with input|output
  · apply List.mem_append_left
    apply List.mem_append_left
    rcases List.mem_cons.mp input with rfl|search
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_append_right _ search
  · exact List.mem_append_right _ output

end ProvableZdr.Llama2c.BuildTokenizer.Encode
