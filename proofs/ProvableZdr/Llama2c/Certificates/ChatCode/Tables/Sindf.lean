import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__sindf.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Sindf
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__sindf" 0 (Fn.__sindf.instrs_b0 place___sindf) := by
  chat_stack_block [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b1 : BlockCertificate "__sindf" 1 (Fn.__sindf.instrs_b1 place___sindf) := by
  chat_stack_block [0, 0, 0, 0, 0, 0, 0, 0, 0] ends chat_return_edge 4 Fn.__sindf.t_b1 place___sindf slots 79

/-- All generated blocks of `__sindf`, in the order used by its image certificate. -/
theorem checked : Sequence "__sindf" 0 Fn.__sindf.instrs_from0 :=
  .cons b0 (.cons b1 (.nil))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Sindf
