import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__math_xflowf.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.MathXflowf
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__math_xflowf" 0 (Fn.__math_xflowf.instrs_b0 place___math_xflowf) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b1 : BlockCertificate "__math_xflowf" 1 (Fn.__math_xflowf.instrs_b1 place___math_xflowf) := by
  chat_stack_block [0] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "__math_xflowf" 2 (Fn.__math_xflowf.instrs_b2 place___math_xflowf) := by
  chat_stack_block [0, 0, 0, 0] ends chat_return_edge 4 Fn.__math_xflowf.t_b2 place___math_xflowf slots 62

/-- All generated blocks of `__math_xflowf`, in the order used by its image certificate. -/
theorem checked : Sequence "__math_xflowf" 0 Fn.__math_xflowf.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.nil)))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.MathXflowf
