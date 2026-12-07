import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.sprintf.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Sprintf
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "sprintf" 0 (Fn.sprintf.instrs_b0 place_sprintf) := by
  chat_stack_block [0, 216, 216, 216, 216, 216, 216] ends chat_neutral_edge 55

private theorem b1 : BlockCertificate "sprintf" 1 (Fn.sprintf.instrs_b1 place_sprintf) := by
  chat_stack_block [216, 216, 216, 216, 216, 216, 216, 216] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "sprintf" 2 (Fn.sprintf.instrs_b2 place_sprintf) := by
  chat_stack_block [216, 216, 216, 216, 216, 216, 216, 216] ends chat_call_edge 4 Fn.sprintf.t_b2 place_sprintf slots 65

private theorem b3 : BlockCertificate "sprintf" 3 (Fn.sprintf.instrs_b3 place_sprintf) := by
  chat_stack_block [216, 0] ends chat_return_edge 55 Fn.sprintf.t_b3 place_sprintf slots 58

/-- All generated blocks of `sprintf`, in the order used by its image certificate. -/
theorem checked : Sequence "sprintf" 0 Fn.sprintf.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.nil))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Sprintf
