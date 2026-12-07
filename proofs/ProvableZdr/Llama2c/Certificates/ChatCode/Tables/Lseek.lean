import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__lseek.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Lseek
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__lseek" 0 (Fn.__lseek.instrs_b0 place___lseek) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b1 : BlockCertificate "__lseek" 1 (Fn.__lseek.instrs_b1 place___lseek) := by
  chat_stack_block [0] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "__lseek" 2 (Fn.__lseek.instrs_b2 place___lseek) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

/-- All generated blocks of `__lseek`, in the order used by its image certificate. -/
theorem checked : Sequence "__lseek" 0 Fn.__lseek.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.nil)))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Lseek
