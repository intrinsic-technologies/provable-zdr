import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__cosdf.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Cosdf
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__cosdf" 0 (Fn.__cosdf.instrs_b0 place___cosdf) := by
  chat_stack_block [0, 0, 0, 0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b1 : BlockCertificate "__cosdf" 1 (Fn.__cosdf.instrs_b1 place___cosdf) := by
  chat_stack_block [0, 0, 0, 0, 0, 0, 0, 0] ends chat_return_edge 4 Fn.__cosdf.t_b1 place___cosdf slots 76

/-- All generated blocks of `__cosdf`, in the order used by its image certificate. -/
theorem checked : Sequence "__cosdf" 0 Fn.__cosdf.instrs_from0 :=
  .cons b0 (.cons b1 (.nil))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Cosdf
