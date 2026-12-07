import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.strnlen.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Strnlen
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "strnlen" 0 (Fn.strnlen.instrs_b0 place_strnlen) := by
  chat_stack_block [0, 8, 8, 8, 16, 16, 16, 24] ends chat_call_edge 67 Fn.strnlen.t_b0 place_strnlen slots 69

private theorem b1 : BlockCertificate "strnlen" 1 (Fn.strnlen.instrs_b1 place_strnlen) := by
  chat_stack_block [24, 24, 24, 24, 24, 24, 16, 8, 0] ends chat_return_edge 71 Fn.strnlen.t_b1 place_strnlen slots 74

/-- All generated blocks of `strnlen`, in the order used by its image certificate. -/
theorem checked : Sequence "strnlen" 0 Fn.strnlen.instrs_from0 :=
  .cons b0 (.cons b1 (.nil))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Strnlen
