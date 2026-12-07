import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.sqrtf.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Sqrtf
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "sqrtf" 0 (Fn.sqrtf.instrs_b0 place_sqrtf) := by
  chat_stack_block [0, 0] ends chat_return_edge 4 Fn.sqrtf.t_b0 place_sqrtf slots 59

/-- All generated blocks of `sqrtf`, in the order used by its image certificate. -/
theorem checked : Sequence "sqrtf" 0 Fn.sqrtf.instrs_from0 :=
  .cons b0 (.nil)

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Sqrtf
