import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.mbsinit.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Mbsinit
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "mbsinit" 0 (Fn.mbsinit.instrs_b0 place_mbsinit) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b1 : BlockCertificate "mbsinit" 1 (Fn.mbsinit.instrs_b1 place_mbsinit) := by
  chat_stack_block [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "mbsinit" 2 (Fn.mbsinit.instrs_b2 place_mbsinit) := by
  chat_stack_block [0] ends chat_return_edge 4 Fn.mbsinit.t_b2 place_mbsinit slots 56

/-- All generated blocks of `mbsinit`, in the order used by its image certificate. -/
theorem checked : Sequence "mbsinit" 0 Fn.mbsinit.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.nil)))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Mbsinit
