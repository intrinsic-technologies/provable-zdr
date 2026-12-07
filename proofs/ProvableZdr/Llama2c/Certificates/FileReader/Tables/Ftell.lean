import ProvableZdr.Llama2c.Certificates.FileReader.Block
import ProvableZdr.Llama2c.Img.Fn.ftell.Instrs

namespace ProvableZdr.Llama2c.Certificates.FileReader.Tables.Ftell
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.FileReader.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : FileBlockCertificate (Fn.ftell.ir place_ftell) "ftell" 0 (Fn.ftell.instrs_b0 place_ftell) := by
  file_stack_block [0, 8, 16, 24, 24, 24, 24] ends file_neutral_edge 59

private theorem b1 : FileBlockCertificate (Fn.ftell.ir place_ftell) "ftell" 1 (Fn.ftell.instrs_b1 place_ftell) := by
  file_stack_block [24, 16, 8, 0] ends file_neutral_edge 62

private theorem b2 : FileBlockCertificate (Fn.ftell.ir place_ftell) "ftell" 2 (Fn.ftell.instrs_b2 place_ftell) := by
  file_stack_block [24] ends file_call_edge 4 Fn.ftell.t_b2 place_ftell slots 55

private theorem b3 : FileBlockCertificate (Fn.ftell.ir place_ftell) "ftell" 3 (Fn.ftell.instrs_b3 place_ftell) := by
  file_stack_block [24, 24, 24] ends file_call_edge 4 Fn.ftell.t_b3 place_ftell slots 59

private theorem b4 : FileBlockCertificate (Fn.ftell.ir place_ftell) "ftell" 4 (Fn.ftell.instrs_b4 place_ftell) := by
  file_stack_block [24, 24, 24] ends file_neutral_edge 4

private theorem b5 : FileBlockCertificate (Fn.ftell.ir place_ftell) "ftell" 5 (Fn.ftell.instrs_b5 place_ftell) := by
  file_stack_block [24, 24] ends file_call_edge 4 Fn.ftell.t_b5 place_ftell slots 57

private theorem b6 : FileBlockCertificate (Fn.ftell.ir place_ftell) "ftell" 6 (Fn.ftell.instrs_b6 place_ftell) := by
  file_stack_block [24, 24, 16, 8, 0] ends file_return_edge 64 Fn.ftell.t_b6 place_ftell slots 67

/-- All generated blocks of `ftell`, in the order used by its image certificate. -/
theorem checked : FileSequence (Fn.ftell.ir place_ftell) "ftell" 0 Fn.ftell.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.nil)))))))

end ProvableZdr.Llama2c.Certificates.FileReader.Tables.Ftell
