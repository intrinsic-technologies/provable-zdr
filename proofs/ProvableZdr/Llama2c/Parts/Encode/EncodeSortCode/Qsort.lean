import ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode.Rows
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapWrites

namespace ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode.Qsort

open Mallocng.ScratchDepth.Interior.Observe

set_option maxRecDepth 100000
set_option maxHeartbeats 70000000

certify_file_blocks_cm qsort 1 as writes

theorem rows : Rows ⟨Img.Fn.qsort.fn, Img.place_qsort⟩ :=
  ⟨writes, by check_decodes, by decide +kernel⟩

end ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode.Qsort
