import ProvableZdr.Llama2c.Certificates.FileReader.Block
import ProvableZdr.Llama2c.Img.Fn.__ofl_add.Instrs

namespace ProvableZdr.Llama2c.Certificates.FileReader.Tables.OflAdd
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.FileReader.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : FileBlockCertificate (Fn.__ofl_add.ir place___ofl_add) "__ofl_add" 0 (Fn.__ofl_add.instrs_b0 place___ofl_add) := by
  file_stack_block [0, 8, 8] ends file_call_edge 55 Fn.__ofl_add.t_b0 place___ofl_add slots 59

private theorem b1 : FileBlockCertificate (Fn.__ofl_add.ir place___ofl_add) "__ofl_add" 1 (Fn.__ofl_add.instrs_b1 place___ofl_add) := by
  file_stack_block [8, 8, 8, 8] ends file_neutral_edge 4

private theorem b2 : FileBlockCertificate (Fn.__ofl_add.ir place___ofl_add) "__ofl_add" 2 (Fn.__ofl_add.instrs_b2 place___ofl_add) := by
  file_stack_block [8] ends file_neutral_edge 4

private theorem b3 : FileBlockCertificate (Fn.__ofl_add.ir place___ofl_add) "__ofl_add" 3 (Fn.__ofl_add.instrs_b3 place___ofl_add) := by
  file_stack_block [8, 8] ends file_call_edge 4 Fn.__ofl_add.t_b3 place___ofl_add slots 56

private theorem b4 : FileBlockCertificate (Fn.__ofl_add.ir place___ofl_add) "__ofl_add" 4 (Fn.__ofl_add.instrs_b4 place___ofl_add) := by
  file_stack_block [8, 8, 0] ends file_return_edge 58 Fn.__ofl_add.t_b4 place___ofl_add slots 61

/-- All generated blocks of `__ofl_add`, in the order used by its image certificate. -/
theorem checked : FileSequence (Fn.__ofl_add.ir place___ofl_add) "__ofl_add" 0 Fn.__ofl_add.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.nil)))))

end ProvableZdr.Llama2c.Certificates.FileReader.Tables.OflAdd
