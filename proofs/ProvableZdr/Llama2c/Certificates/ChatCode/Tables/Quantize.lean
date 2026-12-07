import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge
import ProvableZdr.Llama2c.Img.Fn.quantize.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Quantize
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "quantize" 0 (Fn.quantize.instrs_b0 place_quantize) := by
  chat_stack_block [0, 8, 8, 16, 16, 24, 24, 32, 40] ends chat_push_edge 69 Fn.quantize.t_b0 place_quantize slots 71

private theorem b1 : BlockCertificate "quantize" 1 (Fn.quantize.instrs_b1 place_quantize) := by
  chat_stack_block [48, 72, 72, 72, 72, 72, 72, 72] ends chat_neutral_edge 55

private theorem b2 : BlockCertificate "quantize" 2 (Fn.quantize.instrs_b2 place_quantize) := by
  chat_stack_block [72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "quantize" 3 (Fn.quantize.instrs_b3 place_quantize) := by
  chat_stack_block [72] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "quantize" 4 (Fn.quantize.instrs_b4 place_quantize) := by
  chat_stack_block [72, 72, 72, 72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "quantize" 5 (Fn.quantize.instrs_b5 place_quantize) := by
  chat_stack_block [72, 72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "quantize" 6 (Fn.quantize.instrs_b6 place_quantize) := by
  chat_stack_block [72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b7 : BlockCertificate "quantize" 7 (Fn.quantize.instrs_b7 place_quantize) := by
  chat_stack_block [72, 72, 72, 72, 72, 72, 72] ends chat_call_edge 4 Fn.quantize.t_b7 place_quantize slots 68

private theorem b8 : BlockCertificate "quantize" 8 (Fn.quantize.instrs_b8 place_quantize) := by
  chat_stack_block [72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b9 : BlockCertificate "quantize" 9 (Fn.quantize.instrs_b9 place_quantize) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b10 : BlockCertificate "quantize" 10 (Fn.quantize.instrs_b10 place_quantize) := by
  chat_stack_block [72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b11 : BlockCertificate "quantize" 11 (Fn.quantize.instrs_b11 place_quantize) := by
  chat_stack_block [72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b12 : BlockCertificate "quantize" 12 (Fn.quantize.instrs_b12 place_quantize) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b13 : BlockCertificate "quantize" 13 (Fn.quantize.instrs_b13 place_quantize) := by
  chat_stack_block [72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b14 : BlockCertificate "quantize" 14 (Fn.quantize.instrs_b14 place_quantize) := by
  chat_stack_block [72, 48, 40, 32, 24, 16, 8, 0] ends chat_return_edge 73 Fn.quantize.t_b14 place_quantize slots 76

/-- All generated blocks of `quantize`, in the order used by its image certificate. -/
theorem checked : Sequence "quantize" 0 Fn.quantize.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.nil)))))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Quantize
