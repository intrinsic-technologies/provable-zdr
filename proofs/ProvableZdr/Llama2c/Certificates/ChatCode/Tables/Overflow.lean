import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__overflow.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Overflow
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__overflow" 0 (Fn.__overflow.instrs_b0 place___overflow) := by
  chat_stack_block [0, 8, 8, 24, 24, 24, 24] ends chat_neutral_edge 59

private theorem b1 : BlockCertificate "__overflow" 1 (Fn.__overflow.instrs_b1 place___overflow) := by
  chat_stack_block [24, 24, 24] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "__overflow" 2 (Fn.__overflow.instrs_b2 place___overflow) := by
  chat_stack_block [24, 24, 24] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "__overflow" 3 (Fn.__overflow.instrs_b3 place___overflow) := by
  chat_stack_block [24, 24, 24, 24] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "__overflow" 4 (Fn.__overflow.instrs_b4 place___overflow) := by
  chat_stack_block [24] ends chat_call_edge 4 Fn.__overflow.t_b4 place___overflow slots 55

private theorem b5 : BlockCertificate "__overflow" 5 (Fn.__overflow.instrs_b5 place___overflow) := by
  chat_stack_block [24, 24] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "__overflow" 6 (Fn.__overflow.instrs_b6 place___overflow) := by
  chat_stack_block [24, 24] ends chat_neutral_edge 4

private theorem b7 : BlockCertificate "__overflow" 7 (Fn.__overflow.instrs_b7 place___overflow) := by
  chat_stack_block [24, 24] ends chat_neutral_edge 4

private theorem b8 : BlockCertificate "__overflow" 8 (Fn.__overflow.instrs_b8 place___overflow) := by
  chat_stack_block [24, 24, 24, 24] ends chat_switch_call_edge 4 Fn.__overflow.t_b8 place___overflow slots 62

private theorem b9 : BlockCertificate "__overflow" 9 (Fn.__overflow.instrs_b9 place___overflow) := by
  chat_stack_block [24, 24] ends chat_neutral_edge 4

private theorem b10 : BlockCertificate "__overflow" 10 (Fn.__overflow.instrs_b10 place___overflow) := by
  chat_stack_block [24] ends chat_neutral_edge 4

private theorem b11 : BlockCertificate "__overflow" 11 (Fn.__overflow.instrs_b11 place___overflow) := by
  chat_stack_block [24, 8, 0] ends chat_return_edge 58 Fn.__overflow.t_b11 place___overflow slots 61

/-- All generated blocks of `__overflow`, in the order used by its image certificate. -/
theorem checked : Sequence "__overflow" 0 Fn.__overflow.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.nil))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Overflow
