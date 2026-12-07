import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.vsprintf.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Vsprintf
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "vsprintf" 0 (Fn.vsprintf.instrs_b0 place_vsprintf) := by
  chat_stack_block [0, 0, 0, 0] ends chat_neutral_edge 4

/-- All generated blocks of `vsprintf`, in the order used by its image certificate. -/
theorem checked : Sequence "vsprintf" 0 Fn.vsprintf.instrs_from0 :=
  .cons b0 (.nil)

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Vsprintf
