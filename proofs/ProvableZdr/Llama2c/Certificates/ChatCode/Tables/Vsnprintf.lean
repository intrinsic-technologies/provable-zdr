import ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt
import ProvableZdr.Llama2c.Img.Fn.vsnprintf.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Vsnprintf
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge ProvableZdr.Llama2c.Certificates.ChatCode.RexEdge ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificateExt (Fn.vsnprintf.ir place_vsnprintf) "vsnprintf" 0 (Fn.vsnprintf.instrs_b0 place_vsnprintf) := by
  chat_stack_block_ext [0, 280, 280, 280, 280, 280] ends chat_neutral_edge 55

private theorem b1 : BlockCertificateExt (Fn.vsnprintf.ir place_vsnprintf) "vsnprintf" 1 (Fn.vsnprintf.instrs_b1 place_vsnprintf) := by
  chat_stack_block_ext [280, 280] ends chat_neutral_edge 4

private theorem b2 : BlockCertificateExt (Fn.vsnprintf.ir place_vsnprintf) "vsnprintf" 2 (Fn.vsnprintf.instrs_b2 place_vsnprintf) := by
  chat_stack_block_ext [280, 280, 280, 280] ends chat_neutral_edge 4

private theorem b3 : BlockCertificateExt (Fn.vsnprintf.ir place_vsnprintf) "vsnprintf" 3 (Fn.vsnprintf.instrs_b3 place_vsnprintf) := by
  chat_stack_block_ext [280] ends chat_neutral_edge 4

private theorem b4 : BlockCertificateExt (Fn.vsnprintf.ir place_vsnprintf) "vsnprintf" 4 (Fn.vsnprintf.instrs_b4 place_vsnprintf) := by
  chat_stack_block_ext [280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280] ends chat_call_edge 4 Fn.vsnprintf.t_b4 place_vsnprintf slots 73

private theorem b5 : BlockCertificateExt (Fn.vsnprintf.ir place_vsnprintf) "vsnprintf" 5 (Fn.vsnprintf.instrs_b5 place_vsnprintf) := by
  chat_stack_block_ext [280, 0] ends chat_return_edge 55 Fn.vsnprintf.t_b5 place_vsnprintf slots 58

/-- All generated blocks of `vsnprintf`, in the order used by its image certificate. -/
theorem checked : SequenceExt (Fn.vsnprintf.ir place_vsnprintf) "vsnprintf" 0 Fn.vsnprintf.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.nil))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Vsnprintf
