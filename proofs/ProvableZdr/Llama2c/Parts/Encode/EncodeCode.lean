import ProvableZdr.Llama2c.Parts.Encode.EncodeCode.Rows
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Encode

namespace ProvableZdr.Llama2c.Parts.Encode

open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs.VM Img
open Llama2c.Main.BuildTokenizerSampler Parts.Chat.NativeEncode
open Mallocng.ScratchDepth.Interior.Observe

namespace EncodeCode

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private noncomputable abbrev encodeEntry : Entry KernelData :=
  ⟨Fn.encode.fn, place_encode⟩

private theorem encodeLinked : image.entry "encode" = some encodeEntry := rfl

-- Includes the final cut block and all call and return sources.
certify_file_blocks encode 55 as encodeWrites

private theorem encodeDecodes : table encodeEntry = true := by
  check_decodes

private theorem encodeOffsets : ordinaryOffsets encodeEntry = true := by
  decide +kernel

/-- Every decoded encode instruction has an ordinary decode requirement. -/
private theorem encodeChecked : Llama2c.ReadCheckpoint.CheckpointNoHeapObserve.Checked encodeEntry :=
  ⟨encodeDecodes, by decide +kernel⟩

private theorem encodeRow : Row encodeEntry where
  writes := encodeWrites
  timers := Certificates.ChatCode.Locality.Encode.blocks
  decodes := encodeChecked
  ordinary := encodeOffsets

end EncodeCode

/-- Certify file writes, timer locality, ordinary PCs and decodes for encode blocks. -/
theorem encodeCode : Code ["encode"] := by
  apply EncodeCode.codeOfRows
  intro fn member
  obtain rfl := List.mem_singleton.mp member
  exact ⟨_, EncodeCode.encodeLinked, EncodeCode.encodeRow⟩

end ProvableZdr.Llama2c.Parts.Encode
