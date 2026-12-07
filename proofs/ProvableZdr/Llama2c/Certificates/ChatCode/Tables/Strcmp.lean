import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.strcmp.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Strcmp
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "strcmp" 0 (Fn.strcmp.instrs_b0 place_strcmp) := by
  chat_stack_block [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b1 : BlockCertificate "strcmp" 1 (Fn.strcmp.instrs_b1 place_strcmp) := by
  chat_stack_block [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "strcmp" 2 (Fn.strcmp.instrs_b2 place_strcmp) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "strcmp" 3 (Fn.strcmp.instrs_b3 place_strcmp) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "strcmp" 4 (Fn.strcmp.instrs_b4 place_strcmp) := by
  chat_stack_block [0] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "strcmp" 5 (Fn.strcmp.instrs_b5 place_strcmp) := by
  chat_stack_block [0, 0] ends chat_return_edge 4 Fn.strcmp.t_b5 place_strcmp slots 58

/-- All generated blocks of `strcmp`, in the order used by its image certificate. -/
theorem checked : Sequence "strcmp" 0 Fn.strcmp.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.nil))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Strcmp
