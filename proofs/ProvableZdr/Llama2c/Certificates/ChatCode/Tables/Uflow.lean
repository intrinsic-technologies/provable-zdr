import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__uflow.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Uflow
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__uflow" 0 (Fn.__uflow.instrs_b0 place___uflow) := by
  chat_stack_block [0, 8, 8, 24] ends chat_call_edge 59 Fn.__uflow.t_b0 place___uflow slots 61

private theorem b1 : BlockCertificate "__uflow" 1 (Fn.__uflow.instrs_b1 place___uflow) := by
  chat_stack_block [24, 24] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "__uflow" 2 (Fn.__uflow.instrs_b2 place___uflow) := by
  chat_stack_block [24, 24, 24, 24] ends chat_switch_call_edge 4 Fn.__uflow.t_b2 place___uflow slots 62

private theorem b3 : BlockCertificate "__uflow" 3 (Fn.__uflow.instrs_b3 place___uflow) := by
  chat_stack_block [24, 24] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "__uflow" 4 (Fn.__uflow.instrs_b4 place___uflow) := by
  chat_stack_block [24] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "__uflow" 5 (Fn.__uflow.instrs_b5 place___uflow) := by
  chat_stack_block [24, 8, 0] ends chat_return_edge 58 Fn.__uflow.t_b5 place___uflow slots 61

private theorem b6 : BlockCertificate "__uflow" 6 (Fn.__uflow.instrs_b6 place___uflow) := by
  chat_stack_block [24, 24] ends chat_neutral_edge 4

/-- All generated blocks of `__uflow`, in the order used by its image certificate. -/
theorem checked : Sequence "__uflow" 0 Fn.__uflow.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.nil)))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Uflow
