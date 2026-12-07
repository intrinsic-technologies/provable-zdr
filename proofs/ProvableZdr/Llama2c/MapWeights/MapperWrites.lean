import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms.Registered
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ClosureWrites

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs.VM Llama2c.Main.BuildTokenizerSampler Img

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

certify_file_blocks memory_map_weights 42 as mapperWriteBlocks

theorem mapperCursorWrites {base t s} (cursor : ThreadAt instrs base t s)
    (name : t.fn = "memory_map_weights") : BodyKeeps t.cursor.body := by
  apply BodyKeeps.cursorOfBlocks cursor
  intro e found
  rw [name] at found
  have linked : image.entry "memory_map_weights" = some ⟨Fn.memory_map_weights.fn,place_memory_map_weights⟩ := rfl
  cases Option.some.inj (found.symm.trans linked)
  exact mapperWriteBlocks

end ProvableZdr.Llama2c.MapWeights
