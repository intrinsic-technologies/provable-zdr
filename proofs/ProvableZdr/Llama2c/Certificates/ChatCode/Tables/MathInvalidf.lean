import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__math_invalidf.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.MathInvalidf
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__math_invalidf" 0 (Fn.__math_invalidf.instrs_b0 place___math_invalidf) := by
  chat_stack_block [0, 0, 0] ends chat_return_edge 4 Fn.__math_invalidf.t_b0 place___math_invalidf slots 62

/-- All generated blocks of `__math_invalidf`, in the order used by its image certificate. -/
theorem checked : Sequence "__math_invalidf" 0 Fn.__math_invalidf.instrs_from0 :=
  .cons b0 (.nil)

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.MathInvalidf
