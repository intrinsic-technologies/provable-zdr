import ProvableZdr.Llama2c.Parts.Encode.PairCoreCode.Region
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapWrites
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapObserve
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Sprintf
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Vsprintf
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Vsnprintf
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Vfprintf

namespace ProvableZdr.Llama2c.Parts.Encode.PairHelperCode

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition CallLegs Parts.Chat
open Parts.Chat.NativeEncode
open Llama2c.Main.BuildTokenizerSampler Llama2c.Main.BuildTokenizerSampler.WriteCheck Img
open Llama2c.ReadCheckpoint.CheckpointNoHeapObserve Llama2c.ReadCheckpoint.CheckpointNoHeapWrites
open Mallocng.ScratchDepth.Interior.Observe

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

certify_file_blocks_cm sprintf 4 as sprintfWrites
certify_file_blocks_cm vsprintf 1 as vsprintfWrites
certify_file_blocks_cm vsnprintf 6 as vsnprintfWrites
certify_file_blocks_cm vfprintf 27 as vfprintfWrites

/-- Assemble an entry certificate for a wrapper from its block table and
instruction offsets. In particular, indirect calls in vfprintf carry the
same guarded stack write as direct calls. -/
private theorem wrapper {f : Sym} {e : Entry KernelData}
    (entry : image.entry f = some e)
    (writes : ∀ b body, e.func.blocks b = some body → BodyKeeps body)
    (timers : ∀ b body, e.func.blocks b = some body → ExpiryLocal code body)
    (offsets : PairCoreCode.ordinaryOffsets e = true) (decode : Checked e) : Code [f] := by
  refine PairCoreCode.singletonCode entry ?_ offsets ?_
  · intro b body block
    exact ⟨writes b body block, timers b body block⟩
  · intro l x u eqn ag run
    have found : image.entry u.fn = some e := eqn ▸ entry
    intro _ i _ _ _
    exact runObserved ag run found decode i

theorem sprintfCode : Code ["sprintf"] := by
  apply wrapper (e := ⟨Fn.sprintf.fn, place_sprintf⟩) rfl
    sprintfWrites Certificates.ChatCode.Locality.Sprintf.blocks
  · decide +kernel
  · exact ⟨by check_decodes, by decide +kernel⟩

theorem vsprintfCode : Code ["vsprintf"] := by
  apply wrapper (e := ⟨Fn.vsprintf.fn, place_vsprintf⟩) rfl
    vsprintfWrites Certificates.ChatCode.Locality.Vsprintf.blocks
  · decide +kernel
  · exact ⟨by check_decodes, by decide +kernel⟩

theorem vsnprintfCode : Code ["vsnprintf"] := by
  apply wrapper (e := ⟨Fn.vsnprintf.fn, place_vsnprintf⟩) rfl
    vsnprintfWrites Certificates.ChatCode.Locality.Vsnprintf.blocks
  · decide +kernel
  · exact ⟨by check_decodes, by decide +kernel⟩

theorem vfprintfCode : Code ["vfprintf"] := by
  apply wrapper (e := ⟨Fn.vfprintf.fn, place_vfprintf⟩) rfl
    vfprintfWrites Certificates.ChatCode.Locality.Vfprintf.blocks
  · decide +kernel
  · exact ⟨by check_decodes, by decide +kernel⟩

end ProvableZdr.Llama2c.Parts.Encode.PairHelperCode
