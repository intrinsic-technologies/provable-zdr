import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__stpcpy.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Stpcpy
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__stpcpy" 0 (Fn.__stpcpy.instrs_b0 place___stpcpy) := by
  chat_stack_block [0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b1 : BlockCertificate "__stpcpy" 1 (Fn.__stpcpy.instrs_b1 place___stpcpy) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "__stpcpy" 2 (Fn.__stpcpy.instrs_b2 place___stpcpy) := by
  chat_stack_block [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "__stpcpy" 3 (Fn.__stpcpy.instrs_b3 place___stpcpy) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "__stpcpy" 4 (Fn.__stpcpy.instrs_b4 place___stpcpy) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "__stpcpy" 5 (Fn.__stpcpy.instrs_b5 place___stpcpy) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "__stpcpy" 6 (Fn.__stpcpy.instrs_b6 place___stpcpy) := by
  chat_stack_block [0, 0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b7 : BlockCertificate "__stpcpy" 7 (Fn.__stpcpy.instrs_b7 place___stpcpy) := by
  chat_stack_block [0] ends chat_neutral_edge 4

private theorem b8 : BlockCertificate "__stpcpy" 8 (Fn.__stpcpy.instrs_b8 place___stpcpy) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b9 : BlockCertificate "__stpcpy" 9 (Fn.__stpcpy.instrs_b9 place___stpcpy) := by
  chat_stack_block [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b10 : BlockCertificate "__stpcpy" 10 (Fn.__stpcpy.instrs_b10 place___stpcpy) := by
  chat_stack_block [0] ends chat_return_edge 4 Fn.__stpcpy.t_b10 place___stpcpy slots 56

/-- All generated blocks of `__stpcpy`, in the order used by its image certificate. -/
theorem checked : Sequence "__stpcpy" 0 Fn.__stpcpy.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.nil)))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Stpcpy
