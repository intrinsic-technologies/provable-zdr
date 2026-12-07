import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__strerror_l.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.StrerrorL
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__strerror_l" 0 (Fn.__strerror_l.instrs_b0 place___strerror_l) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b1 : BlockCertificate "__strerror_l" 1 (Fn.__strerror_l.instrs_b1 place___strerror_l) := by
  chat_stack_block [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "__strerror_l" 2 (Fn.__strerror_l.instrs_b2 place___strerror_l) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

/-- All generated blocks of `__strerror_l`, in the order used by its image certificate. -/
theorem checked : Sequence "__strerror_l" 0 Fn.__strerror_l.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.nil)))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.StrerrorL
