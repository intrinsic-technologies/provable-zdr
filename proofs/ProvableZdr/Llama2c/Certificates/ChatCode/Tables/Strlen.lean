import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.strlen.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Strlen
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "strlen" 0 (Fn.strlen.instrs_b0 place_strlen) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b1 : BlockCertificate "strlen" 1 (Fn.strlen.instrs_b1 place_strlen) := by
  chat_stack_block [0] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "strlen" 2 (Fn.strlen.instrs_b2 place_strlen) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "strlen" 3 (Fn.strlen.instrs_b3 place_strlen) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "strlen" 4 (Fn.strlen.instrs_b4 place_strlen) := by
  chat_stack_block [0] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "strlen" 5 (Fn.strlen.instrs_b5 place_strlen) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "strlen" 6 (Fn.strlen.instrs_b6 place_strlen) := by
  chat_stack_block [0] ends chat_neutral_edge 4

private theorem b7 : BlockCertificate "strlen" 7 (Fn.strlen.instrs_b7 place_strlen) := by
  chat_stack_block [0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b8 : BlockCertificate "strlen" 8 (Fn.strlen.instrs_b8 place_strlen) := by
  chat_stack_block [0] ends chat_neutral_edge 4

private theorem b9 : BlockCertificate "strlen" 9 (Fn.strlen.instrs_b9 place_strlen) := by
  chat_stack_block [0] ends chat_neutral_edge 4

private theorem b10 : BlockCertificate "strlen" 10 (Fn.strlen.instrs_b10 place_strlen) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b11 : BlockCertificate "strlen" 11 (Fn.strlen.instrs_b11 place_strlen) := by
  chat_stack_block [0, 0] ends chat_return_edge 4 Fn.strlen.t_b11 place_strlen slots 58

/-- All generated blocks of `strlen`, in the order used by its image certificate. -/
theorem checked : Sequence "strlen" 0 Fn.strlen.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.nil))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Strlen
