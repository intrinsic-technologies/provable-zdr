import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge
import ProvableZdr.Llama2c.Img.Fn.fwrite.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Fwrite
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "fwrite" 0 (Fn.fwrite.instrs_b0 place_fwrite) := by
  chat_stack_block [0, 8, 8, 16, 16, 24, 24, 24, 32, 32] ends chat_push_edge 69 Fn.fwrite.t_b0 place_fwrite slots 73

private theorem b1 : BlockCertificate "fwrite" 1 (Fn.fwrite.instrs_b1 place_fwrite) := by
  chat_stack_block [40, 40, 48, 56, 56, 56, 56, 56, 56] ends chat_neutral_edge 59

private theorem b2 : BlockCertificate "fwrite" 2 (Fn.fwrite.instrs_b2 place_fwrite) := by
  chat_stack_block [56, 56, 56] ends chat_call_edge 4 Fn.fwrite.t_b2 place_fwrite slots 59

private theorem b3 : BlockCertificate "fwrite" 3 (Fn.fwrite.instrs_b3 place_fwrite) := by
  chat_stack_block [56] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "fwrite" 4 (Fn.fwrite.instrs_b4 place_fwrite) := by
  chat_stack_block [56, 56] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "fwrite" 5 (Fn.fwrite.instrs_b5 place_fwrite) := by
  chat_stack_block [56, 56, 56, 56] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "fwrite" 6 (Fn.fwrite.instrs_b6 place_fwrite) := by
  chat_stack_block [56, 48, 48, 40, 32, 24, 16, 8, 0] ends chat_return_edge 75 Fn.fwrite.t_b6 place_fwrite slots 78

private theorem b7 : BlockCertificate "fwrite" 7 (Fn.fwrite.instrs_b7 place_fwrite) := by
  chat_stack_block [56, 56] ends chat_call_edge 4 Fn.fwrite.t_b7 place_fwrite slots 57

private theorem b8 : BlockCertificate "fwrite" 8 (Fn.fwrite.instrs_b8 place_fwrite) := by
  chat_stack_block [56, 56, 56, 56, 56] ends chat_call_edge 4 Fn.fwrite.t_b8 place_fwrite slots 63

private theorem b9 : BlockCertificate "fwrite" 9 (Fn.fwrite.instrs_b9 place_fwrite) := by
  chat_stack_block [56, 56, 56] ends chat_neutral_edge 4

private theorem b10 : BlockCertificate "fwrite" 10 (Fn.fwrite.instrs_b10 place_fwrite) := by
  chat_stack_block [56, 56] ends chat_call_edge 4 Fn.fwrite.t_b10 place_fwrite slots 57

private theorem b11 : BlockCertificate "fwrite" 11 (Fn.fwrite.instrs_b11 place_fwrite) := by
  chat_stack_block [56] ends chat_neutral_edge 4

/-- All generated blocks of `fwrite`, in the order used by its image certificate. -/
theorem checked : Sequence "fwrite" 0 Fn.fwrite.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.nil))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Fwrite
