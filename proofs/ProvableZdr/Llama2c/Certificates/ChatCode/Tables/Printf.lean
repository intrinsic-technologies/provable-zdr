import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.printf.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Printf
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "printf" 0 (Fn.printf.instrs_b0 place_printf) := by
  chat_stack_block [0, 216, 216, 216, 216, 216, 216, 216] ends chat_neutral_edge 55

private theorem b1 : BlockCertificate "printf" 1 (Fn.printf.instrs_b1 place_printf) := by
  chat_stack_block [216, 216, 216, 216, 216, 216, 216, 216] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "printf" 2 (Fn.printf.instrs_b2 place_printf) := by
  chat_stack_block [216, 216, 216, 216, 216, 216, 216, 216, 216, 216] ends chat_call_edge 4 Fn.printf.t_b2 place_printf slots 69

private theorem b3 : BlockCertificate "printf" 3 (Fn.printf.instrs_b3 place_printf) := by
  chat_stack_block [216, 0] ends chat_return_edge 55 Fn.printf.t_b3 place_printf slots 58

/-- All generated blocks of `printf`, in the order used by its image certificate. -/
theorem checked : Sequence "printf" 0 Fn.printf.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.nil))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Printf
