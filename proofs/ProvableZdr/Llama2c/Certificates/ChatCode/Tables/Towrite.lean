import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__towrite.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Towrite
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__towrite" 0 (Fn.__towrite.instrs_b0 place___towrite) := by
  chat_stack_block [0, 0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b1 : BlockCertificate "__towrite" 1 (Fn.__towrite.instrs_b1 place___towrite) := by
  chat_stack_block [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ends chat_return_edge 4 Fn.__towrite.t_b1 place___towrite slots 75

private theorem b2 : BlockCertificate "__towrite" 2 (Fn.__towrite.instrs_b2 place___towrite) := by
  chat_stack_block [0, 0, 0, 0] ends chat_return_edge 4 Fn.__towrite.t_b2 place___towrite slots 61

/-- All generated blocks of `__towrite`, in the order used by its image certificate. -/
theorem checked : Sequence "__towrite" 0 Fn.__towrite.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.nil)))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Towrite
