import ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode.Rows
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapWrites

namespace ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode.QsortR

open Mallocng.ScratchDepth.Interior.Observe

set_option maxRecDepth 100000
set_option maxHeartbeats 70000000

certify_file_blocks_cm __qsort_r 41 as writes

theorem rows : Rows ⟨Img.Fn.__qsort_r.fn, Img.place___qsort_r⟩ :=
  ⟨writes, by check_decodes, by decide +kernel⟩

end ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode.QsortR
