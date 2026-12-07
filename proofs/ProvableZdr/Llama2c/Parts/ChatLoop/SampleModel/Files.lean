import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck
import ProvableZdr.Llama2c.Img.Image

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs
open Llama2c.Main.BuildTokenizerSampler Llama2c.Main.BuildTokenizerSampler.WriteCheck

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

certify_file_blocks __cosdf 2 as files___cosdf
certify_file_blocks __math_invalidf 1 as files___math_invalidf
certify_file_blocks __math_oflowf 1 as files___math_oflowf
certify_file_blocks __math_uflowf 1 as files___math_uflowf
certify_file_blocks __math_xflowf 3 as files___math_xflowf
certify_file_blocks __rem_pio2_large 123 as files___rem_pio2_large
certify_file_blocks __rem_pio2f 13 as files___rem_pio2f
certify_file_blocks __sindf 2 as files___sindf
certify_file_blocks expf 11 as files_expf
certify_file_blocks floor 10 as files_floor
certify_file_blocks forward 233 as files_forward
certify_file_blocks matmul 29 as files_matmul
certify_file_blocks memcpy 8 as files_memcpy
certify_file_blocks memset 14 as files_memset
certify_file_blocks powf 41 as files_powf
certify_file_blocks quantize 15 as files_quantize
certify_file_blocks roundf 12 as files_roundf
certify_file_blocks scalbn 9 as files_scalbn
certify_file_blocks sincosf 49 as files_sincosf
certify_file_blocks sqrtf 1 as files_sqrtf

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel
