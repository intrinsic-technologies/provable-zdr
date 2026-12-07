import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__lctrans_impl.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.LctransImpl
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__lctrans_impl" 0 (Fn.__lctrans_impl.instrs_b0 place___lctrans_impl) := by
  chat_stack_block [0, 0] ends chat_return_edge 4 Fn.__lctrans_impl.t_b0 place___lctrans_impl slots 58

/-- All generated blocks of `__lctrans_impl`, in the order used by its image certificate. -/
theorem checked : Sequence "__lctrans_impl" 0 Fn.__lctrans_impl.instrs_from0 :=
  .cons b0 (.nil)

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.LctransImpl
