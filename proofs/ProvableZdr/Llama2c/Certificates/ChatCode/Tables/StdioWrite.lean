import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__stdio_write.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.StdioWrite
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__stdio_write" 0 (Fn.__stdio_write.instrs_b0 place___stdio_write) := by
  chat_stack_block [0, 8, 8, 8, 16, 24, 32, 40, 48, 104] ends chat_neutral_edge 71

private theorem b1 : BlockCertificate "__stdio_write" 1 (Fn.__stdio_write.instrs_b1 place___stdio_write) := by
  chat_stack_block [104, 104, 104, 104, 104, 104, 104, 104, 104] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "__stdio_write" 2 (Fn.__stdio_write.instrs_b2 place___stdio_write) := by
  chat_stack_block [104, 104] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "__stdio_write" 3 (Fn.__stdio_write.instrs_b3 place___stdio_write) := by
  chat_stack_block [104, 104, 104] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "__stdio_write" 4 (Fn.__stdio_write.instrs_b4 place___stdio_write) := by
  chat_stack_block [104, 104, 104] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "__stdio_write" 5 (Fn.__stdio_write.instrs_b5 place___stdio_write) := by
  chat_stack_block [104, 104, 104, 104, 104, 104, 104, 104, 104] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "__stdio_write" 6 (Fn.__stdio_write.instrs_b6 place___stdio_write) := by
  chat_stack_block [104, 48, 40, 32, 24, 16, 8, 0] ends chat_return_edge 73 Fn.__stdio_write.t_b6 place___stdio_write slots 76

private theorem b7 : BlockCertificate "__stdio_write" 7 (Fn.__stdio_write.instrs_b7 place___stdio_write) := by
  chat_stack_block [104, 104, 104, 104, 104, 104, 104] ends chat_neutral_edge 4

private theorem b8 : BlockCertificate "__stdio_write" 8 (Fn.__stdio_write.instrs_b8 place___stdio_write) := by
  chat_stack_block [104, 104, 104] ends chat_neutral_edge 4

private theorem b9 : BlockCertificate "__stdio_write" 9 (Fn.__stdio_write.instrs_b9 place___stdio_write) := by
  chat_stack_block [104, 104, 104] ends chat_neutral_edge 4

private theorem b10 : BlockCertificate "__stdio_write" 10 (Fn.__stdio_write.instrs_b10 place___stdio_write) := by
  chat_stack_block [104, 104, 104, 104] ends chat_neutral_edge 4

private theorem b11 : BlockCertificate "__stdio_write" 11 (Fn.__stdio_write.instrs_b11 place___stdio_write) := by
  chat_stack_block [104] ends chat_neutral_edge 4

private theorem b12 : BlockCertificate "__stdio_write" 12 (Fn.__stdio_write.instrs_b12 place___stdio_write) := by
  chat_stack_block [104, 104] ends chat_call_edge 4 Fn.__stdio_write.t_b12 place___stdio_write slots 57

private theorem b13 : BlockCertificate "__stdio_write" 13 (Fn.__stdio_write.instrs_b13 place___stdio_write) := by
  chat_stack_block [104, 104] ends chat_neutral_edge 4

private theorem b14 : BlockCertificate "__stdio_write" 14 (Fn.__stdio_write.instrs_b14 place___stdio_write) := by
  chat_stack_block [104, 104] ends chat_neutral_edge 4

private theorem b15 : BlockCertificate "__stdio_write" 15 (Fn.__stdio_write.instrs_b15 place___stdio_write) := by
  chat_stack_block [104, 104, 104, 104] ends chat_neutral_edge 4

private theorem b16 : BlockCertificate "__stdio_write" 16 (Fn.__stdio_write.instrs_b16 place___stdio_write) := by
  chat_stack_block [104, 104, 104, 104, 104, 104] ends chat_neutral_edge 4

/-- All generated blocks of `__stdio_write`, in the order used by its image certificate. -/
theorem checked : Sequence "__stdio_write" 0 Fn.__stdio_write.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.nil)))))))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.StdioWrite
