import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.wrapper_cmp.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.WrapperCmp
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "wrapper_cmp" 0 (Fn.wrapper_cmp.instrs_b0 place_wrapper_cmp) := by
  chat_stack_block [0] ends chat_neutral_edge 4

/-- All generated blocks of `wrapper_cmp`, in the order used by its image certificate. -/
theorem checked : Sequence "wrapper_cmp" 0 Fn.wrapper_cmp.instrs_from0 :=
  .cons b0 (.nil)

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.WrapperCmp
