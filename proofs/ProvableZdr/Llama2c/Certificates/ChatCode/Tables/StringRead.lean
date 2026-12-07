import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.string_read.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.StringRead
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "string_read" 0 (Fn.string_read.instrs_b0 place_string_read) := by
  chat_stack_block [0, 8, 8, 16, 24, 24, 24, 32, 40] ends chat_neutral_edge 69

private theorem b1 : BlockCertificate "string_read" 1 (Fn.string_read.instrs_b1 place_string_read) := by
  chat_stack_block [40, 48, 48, 48, 56, 56, 56, 56] ends chat_call_edge 61 Fn.string_read.t_b1 place_string_read slots 69

private theorem b2 : BlockCertificate "string_read" 2 (Fn.string_read.instrs_b2 place_string_read) := by
  chat_stack_block [56, 56] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "string_read" 3 (Fn.string_read.instrs_b3 place_string_read) := by
  chat_stack_block [56, 56, 56] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "string_read" 4 (Fn.string_read.instrs_b4 place_string_read) := by
  chat_stack_block [56, 56, 56, 56, 56, 56, 56] ends chat_call_edge 4 Fn.string_read.t_b4 place_string_read slots 68

private theorem b5 : BlockCertificate "string_read" 5 (Fn.string_read.instrs_b5 place_string_read) := by
  chat_stack_block [56, 56, 56, 56, 56, 48, 40, 32, 24, 16, 8, 0] ends chat_return_edge 78 Fn.string_read.t_b5 place_string_read slots 81

/-- All generated blocks of `string_read`, in the order used by its image certificate. -/
theorem checked : Sequence "string_read" 0 Fn.string_read.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.nil))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.StringRead
