import ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode.Rows
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapWrites

namespace ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode.WrapperCmp

open Mallocng.ScratchDepth.Interior.Observe

set_option maxRecDepth 100000
set_option maxHeartbeats 70000000

certify_file_blocks_cm wrapper_cmp 1 as writes

theorem rows : Rows ⟨Img.Fn.wrapper_cmp.fn, Img.place_wrapper_cmp⟩ :=
  ⟨writes, by check_decodes, by decide +kernel⟩

end ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode.WrapperCmp
