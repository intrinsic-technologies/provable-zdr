import ProvableZdr.Llama2c.Certificates.FileReader.Block
import ProvableZdr.Llama2c.Img.Fn.close.Instrs

namespace ProvableZdr.Llama2c.Certificates.FileReader.Tables.Close
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.FileReader.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : FileBlockCertificate (Fn.close.ir place_close) "close" 0 (Fn.close.instrs_b0 place_close) := by
  file_stack_block [0, 8] ends file_call_edge 55 Fn.close.t_b0 place_close slots 57

private theorem b1 : FileBlockCertificate (Fn.close.ir place_close) "close" 1 (Fn.close.instrs_b1 place_close) := by
  file_stack_block [8, 16, 16, 16, 24, 24, 24, 24, 24] ends file_call_edge 61 Fn.close.t_b1 place_close slots 71

private theorem b2 : FileBlockCertificate (Fn.close.ir place_close) "close" 2 (Fn.close.instrs_b2 place_close) := by
  file_stack_block [24, 16, 16, 8, 8, 8, 8] ends file_call_edge 60 Fn.close.t_b2 place_close slots 68

private theorem b3 : FileBlockCertificate (Fn.close.ir place_close) "close" 3 (Fn.close.instrs_b3 place_close) := by
  file_stack_block [8, 0] ends file_return_edge 55 Fn.close.t_b3 place_close slots 58

/-- All generated blocks of `close`, in the order used by its image certificate. -/
theorem checked : FileSequence (Fn.close.ir place_close) "close" 0 Fn.close.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.nil))))

end ProvableZdr.Llama2c.Certificates.FileReader.Tables.Close
