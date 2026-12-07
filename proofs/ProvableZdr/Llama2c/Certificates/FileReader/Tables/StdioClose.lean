import ProvableZdr.Llama2c.Certificates.FileReader.Block
import ProvableZdr.Llama2c.Img.Fn.__stdio_close.Instrs

namespace ProvableZdr.Llama2c.Certificates.FileReader.Tables.StdioClose
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.FileReader.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : FileBlockCertificate (Fn.__stdio_close.ir place___stdio_close) "__stdio_close" 0 (Fn.__stdio_close.instrs_b0 place___stdio_close) := by
  file_stack_block [0, 8, 8] ends file_call_edge 55 Fn.__stdio_close.t_b0 place___stdio_close slots 59

private theorem b1 : FileBlockCertificate (Fn.__stdio_close.ir place___stdio_close) "__stdio_close" 1 (Fn.__stdio_close.instrs_b1 place___stdio_close) := by
  file_stack_block [8, 8] ends file_neutral_edge 4

private theorem b2 : FileBlockCertificate (Fn.__stdio_close.ir place___stdio_close) "__stdio_close" 2 (Fn.__stdio_close.instrs_b2 place___stdio_close) := by
  file_stack_block [8] ends file_neutral_edge 4

private theorem b3 : FileBlockCertificate (Fn.__stdio_close.ir place___stdio_close) "__stdio_close" 3 (Fn.__stdio_close.instrs_b3 place___stdio_close) := by
  file_stack_block [8, 8] ends file_call_edge 4 Fn.__stdio_close.t_b3 place___stdio_close slots 57

private theorem b4 : FileBlockCertificate (Fn.__stdio_close.ir place___stdio_close) "__stdio_close" 4 (Fn.__stdio_close.instrs_b4 place___stdio_close) := by
  file_stack_block [8, 0] ends file_return_edge 55 Fn.__stdio_close.t_b4 place___stdio_close slots 58

/-- All generated blocks of `__stdio_close`, in the order used by its image certificate. -/
theorem checked : FileSequence (Fn.__stdio_close.ir place___stdio_close) "__stdio_close" 0 Fn.__stdio_close.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.nil)))))

end ProvableZdr.Llama2c.Certificates.FileReader.Tables.StdioClose
