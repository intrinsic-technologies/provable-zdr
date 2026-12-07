import ProvableZdr.Llama2c.Certificates.FileReader.Block
import ProvableZdr.Llama2c.Img.Fn.strchr.Instrs

namespace ProvableZdr.Llama2c.Certificates.FileReader.Tables.Strchr
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.FileReader.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : FileBlockCertificate (Fn.strchr.ir place_strchr) "strchr" 0 (Fn.strchr.instrs_b0 place_strchr) := by
  file_stack_block [0, 8, 8] ends file_call_edge 55 Fn.strchr.t_b0 place_strchr slots 59

private theorem b1 : FileBlockCertificate (Fn.strchr.ir place_strchr) "strchr" 1 (Fn.strchr.instrs_b1 place_strchr) := by
  file_stack_block [8, 8, 8, 0, 0] ends file_return_edge 60 Fn.strchr.t_b1 place_strchr slots 65

/-- All generated blocks of `strchr`, in the order used by its image certificate. -/
theorem checked : FileSequence (Fn.strchr.ir place_strchr) "strchr" 0 Fn.strchr.instrs_from0 :=
  .cons b0 (.cons b1 (.nil))

end ProvableZdr.Llama2c.Certificates.FileReader.Tables.Strchr
