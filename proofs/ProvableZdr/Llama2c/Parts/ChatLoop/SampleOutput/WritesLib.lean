import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapWrites

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

certify_file_blocks sscanf 4 as writes_sscanf
certify_file_blocks vsscanf 4 as writes_vsscanf
certify_file_blocks __shgetc 10 as writes___shgetc
certify_file_blocks __shlim 3 as writes___shlim
certify_file_blocks_cm __uflow 7 as writes___uflow

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
