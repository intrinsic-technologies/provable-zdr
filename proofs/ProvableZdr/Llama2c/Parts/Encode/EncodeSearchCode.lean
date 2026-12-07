import ProvableZdr.Llama2c.Parts.Encode.EncodeCode.Rows
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapWrites
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Bsearch
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.CompareTokens
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Strcmp

namespace ProvableZdr.Llama2c.Parts.Encode

open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs.VM Img
open Llama2c.Main.BuildTokenizerSampler Parts.Chat.NativeEncode
open Mallocng.ScratchDepth.Interior.Observe

namespace EncodeSearchCode

open EncodeCode (Row)
open scoped EncodeCode
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

namespace Bsearch

private noncomputable abbrev linkedEntry : Entry KernelData :=
  ⟨Fn.bsearch.fn, place_bsearch⟩

theorem linked : image.entry "bsearch" = some linkedEntry := rfl

-- The comparator call in block 3 pushes its return address through a register call.
certify_file_blocks_cm bsearch 9 as writes

private theorem decodes : table linkedEntry = true := by
  check_decodes

theorem row : Row linkedEntry where
  writes := writes
  timers := Certificates.ChatCode.Locality.Bsearch.blocks
  decodes := ⟨decodes, by decide +kernel⟩
  ordinary := by decide +kernel

end Bsearch

namespace CompareTokens

private noncomputable abbrev linkedEntry : Entry KernelData :=
  ⟨Fn.compare_tokens.fn, place_compare_tokens⟩

theorem linked : image.entry "compare_tokens" = some linkedEntry := rfl

certify_file_blocks compare_tokens 1 as writes

private theorem decodes : table linkedEntry = true := by
  check_decodes

theorem row : Row linkedEntry where
  writes := writes
  timers := Certificates.ChatCode.Locality.CompareTokens.blocks
  decodes := ⟨decodes, by decide +kernel⟩
  ordinary := by decide +kernel

end CompareTokens

namespace Strcmp

private noncomputable abbrev linkedEntry : Entry KernelData :=
  ⟨Fn.strcmp.fn, place_strcmp⟩

theorem linked : image.entry "strcmp" = some linkedEntry := rfl

certify_file_blocks strcmp 6 as writes

private theorem decodes : table linkedEntry = true := by
  check_decodes

theorem row : Row linkedEntry where
  writes := writes
  timers := Certificates.ChatCode.Locality.Strcmp.blocks
  decodes := ⟨decodes, by decide +kernel⟩
  ordinary := by decide +kernel

end Strcmp

end EncodeSearchCode

/-- Certify bsearch, compare_tokens and strcmp at represented instruction sources. -/
theorem encodeSearchCode : Code searchNames := by
  apply EncodeCode.codeOfRows
  intro fn member
  simp only [searchNames, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨_, EncodeSearchCode.Bsearch.linked, EncodeSearchCode.Bsearch.row⟩
  · exact ⟨_, EncodeSearchCode.CompareTokens.linked, EncodeSearchCode.CompareTokens.row⟩
  · exact ⟨_, EncodeSearchCode.Strcmp.linked, EncodeSearchCode.Strcmp.row⟩

end ProvableZdr.Llama2c.Parts.Encode
