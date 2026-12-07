import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.roundf.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Roundf
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "roundf" 0 (Fn.roundf.instrs_b0 place_roundf) := by
  chat_stack_block [0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b1 : BlockCertificate "roundf" 1 (Fn.roundf.instrs_b1 place_roundf) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "roundf" 2 (Fn.roundf.instrs_b2 place_roundf) := by
  chat_stack_block [0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "roundf" 3 (Fn.roundf.instrs_b3 place_roundf) := by
  chat_stack_block [0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "roundf" 4 (Fn.roundf.instrs_b4 place_roundf) := by
  chat_stack_block [0] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "roundf" 5 (Fn.roundf.instrs_b5 place_roundf) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "roundf" 6 (Fn.roundf.instrs_b6 place_roundf) := by
  chat_stack_block [0] ends chat_return_edge 4 Fn.roundf.t_b6 place_roundf slots 56

private theorem b7 : BlockCertificate "roundf" 7 (Fn.roundf.instrs_b7 place_roundf) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b8 : BlockCertificate "roundf" 8 (Fn.roundf.instrs_b8 place_roundf) := by
  chat_stack_block [0, 0, 0, 0] ends chat_return_edge 4 Fn.roundf.t_b8 place_roundf slots 62

private theorem b9 : BlockCertificate "roundf" 9 (Fn.roundf.instrs_b9 place_roundf) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b10 : BlockCertificate "roundf" 10 (Fn.roundf.instrs_b10 place_roundf) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b11 : BlockCertificate "roundf" 11 (Fn.roundf.instrs_b11 place_roundf) := by
  chat_stack_block [0, 0] ends chat_return_edge 4 Fn.roundf.t_b11 place_roundf slots 58

/-- All generated blocks of `roundf`, in the order used by its image certificate. -/
theorem checked : Sequence "roundf" 0 Fn.roundf.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.nil))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Roundf
