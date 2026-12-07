import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.vsscanf.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Vsscanf
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "vsscanf" 0 (Fn.vsscanf.instrs_b0 place_vsscanf) := by
  chat_stack_block [0, 248, 248, 248, 248] ends chat_neutral_edge 55

private theorem b1 : BlockCertificate "vsscanf" 1 (Fn.vsscanf.instrs_b1 place_vsscanf) := by
  chat_stack_block [248] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "vsscanf" 2 (Fn.vsscanf.instrs_b2 place_vsscanf) := by
  chat_stack_block [248, 248, 248, 248, 248, 248, 248] ends chat_call_edge 4 Fn.vsscanf.t_b2 place_vsscanf slots 63

private theorem b3 : BlockCertificate "vsscanf" 3 (Fn.vsscanf.instrs_b3 place_vsscanf) := by
  chat_stack_block [248, 0] ends chat_return_edge 55 Fn.vsscanf.t_b3 place_vsscanf slots 58

/-- All generated blocks of `vsscanf`, in the order used by its image certificate. -/
theorem checked : Sequence "vsscanf" 0 Fn.vsscanf.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.nil))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Vsscanf
