import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__stdout_write.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.StdoutWrite
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__stdout_write" 0 (Fn.__stdout_write.instrs_b0 place___stdout_write) := by
  chat_stack_block [0, 0, 0, 0, 0, 24, 24, 24] ends chat_neutral_edge 63

private theorem b1 : BlockCertificate "__stdout_write" 1 (Fn.__stdout_write.instrs_b1 place___stdout_write) := by
  chat_stack_block [24, 24, 24, 24] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "__stdout_write" 2 (Fn.__stdout_write.instrs_b2 place___stdout_write) := by
  chat_stack_block [24] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "__stdout_write" 3 (Fn.__stdout_write.instrs_b3 place___stdout_write) := by
  chat_stack_block [24, 24] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "__stdout_write" 4 (Fn.__stdout_write.instrs_b4 place___stdout_write) := by
  chat_stack_block [24] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "__stdout_write" 5 (Fn.__stdout_write.instrs_b5 place___stdout_write) := by
  chat_stack_block [24, 24, 24, 24] ends chat_call_edge 4 Fn.__stdout_write.t_b5 place___stdout_write slots 61

private theorem b6 : BlockCertificate "__stdout_write" 6 (Fn.__stdout_write.instrs_b6 place___stdout_write) := by
  chat_stack_block [24, 0] ends chat_return_edge 55 Fn.__stdout_write.t_b6 place___stdout_write slots 58

/-- All generated blocks of `__stdout_write`, in the order used by its image certificate. -/
theorem checked : Sequence "__stdout_write" 0 Fn.__stdout_write.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.nil)))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.StdoutWrite
