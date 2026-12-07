import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__lctrans.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Lctrans
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__lctrans" 0 (Fn.__lctrans.instrs_b0 place___lctrans) := by
  chat_stack_block [0] ends chat_neutral_edge 4

/-- All generated blocks of `__lctrans`, in the order used by its image certificate. -/
theorem checked : Sequence "__lctrans" 0 Fn.__lctrans.instrs_from0 :=
  .cons b0 (.nil)

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Lctrans
