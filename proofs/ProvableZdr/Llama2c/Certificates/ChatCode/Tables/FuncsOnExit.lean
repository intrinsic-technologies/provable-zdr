import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__funcs_on_exit.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.FuncsOnExit
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__funcs_on_exit" 0 (Fn.__funcs_on_exit.instrs_b0 place___funcs_on_exit) := by
  chat_stack_block [0] ends chat_return_edge 4 Fn.__funcs_on_exit.t_b0 place___funcs_on_exit slots 56

/-- All generated blocks of `__funcs_on_exit`, in the order used by its image certificate. -/
theorem checked : Sequence "__funcs_on_exit" 0 Fn.__funcs_on_exit.instrs_from0 :=
  .cons b0 (.nil)

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.FuncsOnExit
