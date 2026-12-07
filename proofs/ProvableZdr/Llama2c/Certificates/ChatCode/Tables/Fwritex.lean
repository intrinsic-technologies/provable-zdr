import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Certificates.ChatCode.RexEdge
import ProvableZdr.Llama2c.Img.Fn.__fwritex.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Fwritex
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block ProvableZdr.Llama2c.Certificates.ChatCode.RexEdge

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__fwritex" 0 (Fn.__fwritex.instrs_b0 place___fwritex) := by
  chat_stack_block [0, 8, 16, 16, 24, 24, 32, 32, 40, 40, 40] ends chat_neutral_edge 69

private theorem b1 : BlockCertificate "__fwritex" 1 (Fn.__fwritex.instrs_b1 place___fwritex) := by
  chat_stack_block [40, 40, 40, 40] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "__fwritex" 2 (Fn.__fwritex.instrs_b2 place___fwritex) := by
  chat_stack_block [40, 40, 40, 40] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "__fwritex" 3 (Fn.__fwritex.instrs_b3 place___fwritex) := by
  chat_stack_block [40] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "__fwritex" 4 (Fn.__fwritex.instrs_b4 place___fwritex) := by
  chat_stack_block [40, 40, 40] ends chat_call_edge 4 Fn.__fwritex.t_b4 place___fwritex slots 59

private theorem b5 : BlockCertificate "__fwritex" 5 (Fn.__fwritex.instrs_b5 place___fwritex) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "__fwritex" 6 (Fn.__fwritex.instrs_b6 place___fwritex) := by
  chat_stack_block [40, 32, 24, 16, 8, 0] ends chat_return_edge 68 Fn.__fwritex.t_b6 place___fwritex slots 71

private theorem b7 : BlockCertificate "__fwritex" 7 (Fn.__fwritex.instrs_b7 place___fwritex) := by
  chat_stack_block [40, 40] ends chat_call_edge 4 Fn.__fwritex.t_b7 place___fwritex slots 57

private theorem b8 : BlockCertificate "__fwritex" 8 (Fn.__fwritex.instrs_b8 place___fwritex) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

private theorem b9 : BlockCertificate "__fwritex" 9 (Fn.__fwritex.instrs_b9 place___fwritex) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

private theorem b10 : BlockCertificate "__fwritex" 10 (Fn.__fwritex.instrs_b10 place___fwritex) := by
  chat_stack_block [40, 32, 32, 32, 32, 32, 24, 16, 8, 0] ends chat_neutral_edge 76

private theorem b11 : BlockCertificate "__fwritex" 11 (Fn.__fwritex.instrs_b11 place___fwritex) := by
  chat_stack_block [40] ends chat_neutral_edge 4

private theorem b12 : BlockCertificate "__fwritex" 12 (Fn.__fwritex.instrs_b12 place___fwritex) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

private theorem b13 : BlockCertificate "__fwritex" 13 (Fn.__fwritex.instrs_b13 place___fwritex) := by
  chat_stack_block [40, 40, 40] ends chat_neutral_edge 4

private theorem b14 : BlockCertificate "__fwritex" 14 (Fn.__fwritex.instrs_b14 place___fwritex) := by
  chat_stack_block [40, 40, 40, 40] ends chat_switch_call_rex_edge 4 Fn.__fwritex.t_b14 place___fwritex slots 62

private theorem b15 : BlockCertificate "__fwritex" 15 (Fn.__fwritex.instrs_b15 place___fwritex) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

private theorem b16 : BlockCertificate "__fwritex" 16 (Fn.__fwritex.instrs_b16 place___fwritex) := by
  chat_stack_block [40, 40, 40, 40, 40] ends chat_neutral_edge 4

private theorem b17 : BlockCertificate "__fwritex" 17 (Fn.__fwritex.instrs_b17 place___fwritex) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

/-- All generated blocks of `__fwritex`, in the order used by its image certificate. -/
theorem checked : Sequence "__fwritex" 0 Fn.__fwritex.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.nil))))))))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Fwritex
