import ProvableZdr.Llama2c.Certificates.FileReader.Block
import ProvableZdr.Llama2c.Img.Fn.fseek.Instrs

namespace ProvableZdr.Llama2c.Certificates.FileReader.Tables.Fseek
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.FileReader.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : FileBlockCertificate (Fn.fseek.ir place_fseek) "fseek" 0 (Fn.fseek.instrs_b0 place_fseek) := by
  file_stack_block [0, 8, 16, 24, 24, 40, 40, 40] ends file_neutral_edge 63

private theorem b1 : FileBlockCertificate (Fn.fseek.ir place_fseek) "fseek" 1 (Fn.fseek.instrs_b1 place_fseek) := by
  file_stack_block [40, 24, 16, 8, 0] ends file_neutral_edge 64

private theorem b2 : FileBlockCertificate (Fn.fseek.ir place_fseek) "fseek" 2 (Fn.fseek.instrs_b2 place_fseek) := by
  file_stack_block [40, 40, 40] ends file_call_edge 4 Fn.fseek.t_b2 place_fseek slots 57

private theorem b3 : FileBlockCertificate (Fn.fseek.ir place_fseek) "fseek" 3 (Fn.fseek.instrs_b3 place_fseek) := by
  file_stack_block [40, 40, 40, 40, 40] ends file_call_edge 4 Fn.fseek.t_b3 place_fseek slots 63

private theorem b4 : FileBlockCertificate (Fn.fseek.ir place_fseek) "fseek" 4 (Fn.fseek.instrs_b4 place_fseek) := by
  file_stack_block [40, 40, 40] ends file_neutral_edge 4

private theorem b5 : FileBlockCertificate (Fn.fseek.ir place_fseek) "fseek" 5 (Fn.fseek.instrs_b5 place_fseek) := by
  file_stack_block [40, 40] ends file_call_edge 4 Fn.fseek.t_b5 place_fseek slots 57

private theorem b6 : FileBlockCertificate (Fn.fseek.ir place_fseek) "fseek" 6 (Fn.fseek.instrs_b6 place_fseek) := by
  file_stack_block [40, 24, 24, 16, 8, 0] ends file_return_edge 66 Fn.fseek.t_b6 place_fseek slots 69

/-- All generated blocks of `fseek`, in the order used by its image certificate. -/
theorem checked : FileSequence (Fn.fseek.ir place_fseek) "fseek" 0 Fn.fseek.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.nil)))))))

end ProvableZdr.Llama2c.Certificates.FileReader.Tables.Fseek
