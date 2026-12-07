import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.strcpy.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Strcpy
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "strcpy" 0 (Fn.strcpy.instrs_b0 place_strcpy) := by
  chat_stack_block [0, 8, 8] ends chat_call_edge 55 Fn.strcpy.t_b0 place_strcpy slots 59

private theorem b1 : BlockCertificate "strcpy" 1 (Fn.strcpy.instrs_b1 place_strcpy) := by
  chat_stack_block [8, 8, 0] ends chat_return_edge 58 Fn.strcpy.t_b1 place_strcpy slots 61

/-- All generated blocks of `strcpy`, in the order used by its image certificate. -/
theorem checked : Sequence "strcpy" 0 Fn.strcpy.instrs_from0 :=
  .cons b0 (.cons b1 (.nil))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Strcpy
