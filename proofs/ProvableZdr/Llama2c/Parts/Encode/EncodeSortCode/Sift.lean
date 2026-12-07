import ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode.Rows
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapWrites

namespace ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode.Sift

open Mallocng.ScratchDepth.Interior.Observe

set_option maxRecDepth 100000
set_option maxHeartbeats 70000000

certify_file_blocks_cm sift 14 as writes

theorem rows : Rows ⟨Img.Fn.sift.fn, Img.place_sift⟩ :=
  ⟨writes, by check_decodes, by decide +kernel⟩

end ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode.Sift
