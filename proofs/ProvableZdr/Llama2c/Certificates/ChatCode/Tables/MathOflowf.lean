import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__math_oflowf.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.MathOflowf
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__math_oflowf" 0 (Fn.__math_oflowf.instrs_b0 place___math_oflowf) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

/-- All generated blocks of `__math_oflowf`, in the order used by its image certificate. -/
theorem checked : Sequence "__math_oflowf" 0 Fn.__math_oflowf.instrs_from0 :=
  .cons b0 (.nil)

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.MathOflowf
