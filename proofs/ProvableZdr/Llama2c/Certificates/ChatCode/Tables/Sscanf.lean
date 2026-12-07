import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.sscanf.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Sscanf
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "sscanf" 0 (Fn.sscanf.instrs_b0 place_sscanf) := by
  chat_stack_block [0, 216, 216, 216, 216, 216, 216] ends chat_neutral_edge 55

private theorem b1 : BlockCertificate "sscanf" 1 (Fn.sscanf.instrs_b1 place_sscanf) := by
  chat_stack_block [216, 216, 216, 216, 216, 216, 216, 216] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "sscanf" 2 (Fn.sscanf.instrs_b2 place_sscanf) := by
  chat_stack_block [216, 216, 216, 216, 216, 216, 216, 216] ends chat_call_edge 4 Fn.sscanf.t_b2 place_sscanf slots 65

private theorem b3 : BlockCertificate "sscanf" 3 (Fn.sscanf.instrs_b3 place_sscanf) := by
  chat_stack_block [216, 0] ends chat_return_edge 55 Fn.sscanf.t_b3 place_sscanf slots 58

/-- All generated blocks of `sscanf`, in the order used by its image certificate. -/
theorem checked : Sequence "sscanf" 0 Fn.sscanf.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.nil))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Sscanf
