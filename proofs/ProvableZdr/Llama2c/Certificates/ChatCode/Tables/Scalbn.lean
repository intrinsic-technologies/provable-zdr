import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.scalbn.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Scalbn
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "scalbn" 0 (Fn.scalbn.instrs_b0 place_scalbn) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b1 : BlockCertificate "scalbn" 1 (Fn.scalbn.instrs_b1 place_scalbn) := by
  chat_stack_block [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "scalbn" 2 (Fn.scalbn.instrs_b2 place_scalbn) := by
  chat_stack_block [0, 0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "scalbn" 3 (Fn.scalbn.instrs_b3 place_scalbn) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "scalbn" 4 (Fn.scalbn.instrs_b4 place_scalbn) := by
  chat_stack_block [0] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "scalbn" 5 (Fn.scalbn.instrs_b5 place_scalbn) := by
  chat_stack_block [0, 0, 0, 0] ends chat_return_edge 4 Fn.scalbn.t_b5 place_scalbn slots 63

private theorem b6 : BlockCertificate "scalbn" 6 (Fn.scalbn.instrs_b6 place_scalbn) := by
  chat_stack_block [0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b7 : BlockCertificate "scalbn" 7 (Fn.scalbn.instrs_b7 place_scalbn) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b8 : BlockCertificate "scalbn" 8 (Fn.scalbn.instrs_b8 place_scalbn) := by
  chat_stack_block [0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

/-- All generated blocks of `scalbn`, in the order used by its image certificate. -/
theorem checked : Sequence "scalbn" 0 Fn.scalbn.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.nil)))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Scalbn
