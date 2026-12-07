import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__stdio_read.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.StdioRead
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__stdio_read" 0 (Fn.__stdio_read.instrs_b0 place___stdio_read) := by
  chat_stack_block [0, 8, 8, 16, 16, 24, 24, 24, 56, 56] ends chat_neutral_edge 69

private theorem b1 : BlockCertificate "__stdio_read" 1 (Fn.__stdio_read.instrs_b1 place___stdio_read) := by
  chat_stack_block [56, 56, 56, 56, 56, 56, 56, 56, 56] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "__stdio_read" 2 (Fn.__stdio_read.instrs_b2 place___stdio_read) := by
  chat_stack_block [56, 56, 56] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "__stdio_read" 3 (Fn.__stdio_read.instrs_b3 place___stdio_read) := by
  chat_stack_block [56] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "__stdio_read" 4 (Fn.__stdio_read.instrs_b4 place___stdio_read) := by
  chat_stack_block [56, 56] ends chat_call_edge 4 Fn.__stdio_read.t_b4 place___stdio_read slots 57

private theorem b5 : BlockCertificate "__stdio_read" 5 (Fn.__stdio_read.instrs_b5 place___stdio_read) := by
  chat_stack_block [56, 56] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "__stdio_read" 6 (Fn.__stdio_read.instrs_b6 place___stdio_read) := by
  chat_stack_block [56, 56, 56, 56] ends chat_neutral_edge 4

private theorem b7 : BlockCertificate "__stdio_read" 7 (Fn.__stdio_read.instrs_b7 place___stdio_read) := by
  chat_stack_block [56, 56, 56, 56, 56, 56, 56, 56, 56] ends chat_neutral_edge 4

private theorem b8 : BlockCertificate "__stdio_read" 8 (Fn.__stdio_read.instrs_b8 place___stdio_read) := by
  chat_stack_block [56, 56] ends chat_neutral_edge 4

private theorem b9 : BlockCertificate "__stdio_read" 9 (Fn.__stdio_read.instrs_b9 place___stdio_read) := by
  chat_stack_block [56] ends chat_neutral_edge 4

private theorem b10 : BlockCertificate "__stdio_read" 10 (Fn.__stdio_read.instrs_b10 place___stdio_read) := by
  chat_stack_block [56, 56] ends chat_call_edge 4 Fn.__stdio_read.t_b10 place___stdio_read slots 57

private theorem b11 : BlockCertificate "__stdio_read" 11 (Fn.__stdio_read.instrs_b11 place___stdio_read) := by
  chat_stack_block [56] ends chat_neutral_edge 4

private theorem b12 : BlockCertificate "__stdio_read" 12 (Fn.__stdio_read.instrs_b12 place___stdio_read) := by
  chat_stack_block [56, 56, 56, 56, 56, 56] ends chat_neutral_edge 4

private theorem b13 : BlockCertificate "__stdio_read" 13 (Fn.__stdio_read.instrs_b13 place___stdio_read) := by
  chat_stack_block [56, 24, 24, 16, 8, 0] ends chat_return_edge 66 Fn.__stdio_read.t_b13 place___stdio_read slots 69

private theorem b14 : BlockCertificate "__stdio_read" 14 (Fn.__stdio_read.instrs_b14 place___stdio_read) := by
  chat_stack_block [56, 56, 56, 56, 56] ends chat_neutral_edge 4

/-- All generated blocks of `__stdio_read`, in the order used by its image certificate. -/
theorem checked : Sequence "__stdio_read" 0 Fn.__stdio_read.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.nil)))))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.StdioRead
