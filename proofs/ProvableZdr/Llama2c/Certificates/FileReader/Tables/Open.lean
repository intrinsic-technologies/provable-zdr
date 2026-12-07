import ProvableZdr.Llama2c.Certificates.FileReader.Block
import ProvableZdr.Llama2c.Img.Fn.open_.Instrs

namespace ProvableZdr.Llama2c.Certificates.FileReader.Tables.Open
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.FileReader.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : FileBlockCertificate (Fn.open_.ir place_open_) "open" 0 (Fn.open_.instrs_b0 place_open_) := by
  file_stack_block [0, 8, 8, 88, 88, 88] ends file_neutral_edge 59

private theorem b1 : FileBlockCertificate (Fn.open_.ir place_open_) "open" 1 (Fn.open_.instrs_b1 place_open_) := by
  file_stack_block [88, 88, 88, 88, 88] ends file_neutral_edge 4

private theorem b2 : FileBlockCertificate (Fn.open_.ir place_open_) "open" 2 (Fn.open_.instrs_b2 place_open_) := by
  file_stack_block [88, 88, 88, 88, 88, 88] ends file_neutral_edge 4

private theorem b3 : FileBlockCertificate (Fn.open_.ir place_open_) "open" 3 (Fn.open_.instrs_b3 place_open_) := by
  file_stack_block [88, 96, 96, 96, 96, 104, 104, 104, 104, 104] ends file_call_edge 63 Fn.open_.t_b3 place_open_ slots 73

private theorem b4 : FileBlockCertificate (Fn.open_.ir place_open_) "open" 4 (Fn.open_.instrs_b4 place_open_) := by
  file_stack_block [104, 96, 88, 88, 88] ends file_neutral_edge 59

private theorem b5 : FileBlockCertificate (Fn.open_.ir place_open_) "open" 5 (Fn.open_.instrs_b5 place_open_) := by
  file_stack_block [88, 88] ends file_neutral_edge 4

private theorem b6 : FileBlockCertificate (Fn.open_.ir place_open_) "open" 6 (Fn.open_.instrs_b6 place_open_) := by
  file_stack_block [88, 88, 88] ends file_neutral_edge 4

private theorem b7 : FileBlockCertificate (Fn.open_.ir place_open_) "open" 7 (Fn.open_.instrs_b7 place_open_) := by
  file_stack_block [88] ends file_neutral_edge 4

private theorem b8 : FileBlockCertificate (Fn.open_.ir place_open_) "open" 8 (Fn.open_.instrs_b8 place_open_) := by
  file_stack_block [88] ends file_call_edge 4 Fn.open_.t_b8 place_open_ slots 55

private theorem b9 : FileBlockCertificate (Fn.open_.ir place_open_) "open" 9 (Fn.open_.instrs_b9 place_open_) := by
  file_stack_block [88, 8, 0] ends file_return_edge 58 Fn.open_.t_b9 place_open_ slots 61

/-- All generated blocks of `open`, in the order used by its image certificate. -/
theorem checked : FileSequence (Fn.open_.ir place_open_) "open" 0 Fn.open_.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.nil))))))))))

end ProvableZdr.Llama2c.Certificates.FileReader.Tables.Open
