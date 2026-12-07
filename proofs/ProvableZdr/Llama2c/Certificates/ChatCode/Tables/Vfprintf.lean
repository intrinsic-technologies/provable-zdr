import ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt
import ProvableZdr.Llama2c.Img.Fn.vfprintf.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Vfprintf
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge ProvableZdr.Llama2c.Certificates.ChatCode.RexEdge ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 0 (Fn.vfprintf.instrs_b0 place_vfprintf) := by
  chat_stack_block_ext [0, 8, 8, 16, 24, 32, 40, 48, 48, 48, 408, 408, 408] ends chat_neutral_edge 73

private theorem b1 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 1 (Fn.vfprintf.instrs_b1 place_vfprintf) := by
  chat_stack_block_ext [408, 408, 408, 408, 408, 408, 408, 408, 408, 408, 408, 408] ends chat_call_edge 4 Fn.vfprintf.t_b1 place_vfprintf slots 72

private theorem b2 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 2 (Fn.vfprintf.instrs_b2 place_vfprintf) := by
  chat_stack_block_ext [408, 408] ends chat_neutral_edge 4

private theorem b3 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 3 (Fn.vfprintf.instrs_b3 place_vfprintf) := by
  chat_stack_block_ext [408, 408, 408, 408] ends chat_neutral_edge 4

private theorem b4 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 4 (Fn.vfprintf.instrs_b4 place_vfprintf) := by
  chat_stack_block_ext [408, 408, 408, 408, 408, 408, 408, 408] ends chat_neutral_edge 4

private theorem b5 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 5 (Fn.vfprintf.instrs_b5 place_vfprintf) := by
  chat_stack_block_ext [408, 408, 408, 408, 408, 408, 408, 408, 408, 408, 408] ends chat_call_edge 4 Fn.vfprintf.t_b5 place_vfprintf slots 70

private theorem b6 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 6 (Fn.vfprintf.instrs_b6 place_vfprintf) := by
  chat_stack_block_ext [408, 408] ends chat_neutral_edge 4

private theorem b7 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 7 (Fn.vfprintf.instrs_b7 place_vfprintf) := by
  chat_stack_block_ext [408, 408, 408, 408, 408, 408] ends chat_call_edge 4 Fn.vfprintf.t_b7 place_vfprintf slots 65

private theorem b8 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 8 (Fn.vfprintf.instrs_b8 place_vfprintf) := by
  chat_stack_block_ext [408] ends chat_neutral_edge 4

private theorem b9 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 9 (Fn.vfprintf.instrs_b9 place_vfprintf) := by
  chat_stack_block_ext [408, 408] ends chat_neutral_edge 4

private theorem b10 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 10 (Fn.vfprintf.instrs_b10 place_vfprintf) := by
  chat_stack_block_ext [408, 408, 408, 408] ends chat_switch_call_edge 4 Fn.vfprintf.t_b10 place_vfprintf slots 62

private theorem b11 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 11 (Fn.vfprintf.instrs_b11 place_vfprintf) := by
  chat_stack_block_ext [408, 408] ends chat_neutral_edge 4

private theorem b12 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 12 (Fn.vfprintf.instrs_b12 place_vfprintf) := by
  chat_stack_block_ext [408, 408, 408, 408, 408, 408] ends chat_neutral_edge 4

private theorem b13 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 13 (Fn.vfprintf.instrs_b13 place_vfprintf) := by
  chat_stack_block_ext [408, 408, 408, 408, 408, 408, 408, 408, 408] ends chat_neutral_edge 4

private theorem b14 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 14 (Fn.vfprintf.instrs_b14 place_vfprintf) := by
  chat_stack_block_ext [408, 48, 48, 40, 32, 24, 16, 8, 0] ends chat_return_edge 75 Fn.vfprintf.t_b14 place_vfprintf slots 78

private theorem b15 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 15 (Fn.vfprintf.instrs_b15 place_vfprintf) := by
  chat_stack_block_ext [408, 408] ends chat_call_edge 4 Fn.vfprintf.t_b15 place_vfprintf slots 57

private theorem b16 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 16 (Fn.vfprintf.instrs_b16 place_vfprintf) := by
  chat_stack_block_ext [408, 408] ends chat_neutral_edge 4

private theorem b17 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 17 (Fn.vfprintf.instrs_b17 place_vfprintf) := by
  chat_stack_block_ext [408, 408] ends chat_neutral_edge 4

private theorem b18 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 18 (Fn.vfprintf.instrs_b18 place_vfprintf) := by
  chat_stack_block_ext [408, 408, 408, 408, 408, 408] ends chat_call_edge 4 Fn.vfprintf.t_b18 place_vfprintf slots 65

private theorem b19 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 19 (Fn.vfprintf.instrs_b19 place_vfprintf) := by
  chat_stack_block_ext [408, 408] ends chat_neutral_edge 4

private theorem b20 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 20 (Fn.vfprintf.instrs_b20 place_vfprintf) := by
  chat_stack_block_ext [408, 408, 408] ends chat_call_edge 4 Fn.vfprintf.t_b20 place_vfprintf slots 59

private theorem b21 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 21 (Fn.vfprintf.instrs_b21 place_vfprintf) := by
  chat_stack_block_ext [408, 408] ends chat_neutral_edge 4

private theorem b22 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 22 (Fn.vfprintf.instrs_b22 place_vfprintf) := by
  chat_stack_block_ext [408] ends chat_neutral_edge 4

private theorem b23 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 23 (Fn.vfprintf.instrs_b23 place_vfprintf) := by
  chat_stack_block_ext [408, 408] ends chat_neutral_edge 4

private theorem b24 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 24 (Fn.vfprintf.instrs_b24 place_vfprintf) := by
  chat_stack_block_ext [408, 408] ends chat_call_edge 4 Fn.vfprintf.t_b24 place_vfprintf slots 57

private theorem b25 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 25 (Fn.vfprintf.instrs_b25 place_vfprintf) := by
  chat_stack_block_ext [408] ends chat_neutral_edge 4

private theorem b26 : BlockCertificateExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 26 (Fn.vfprintf.instrs_b26 place_vfprintf) := by
  chat_stack_block_ext [408, 408] ends chat_neutral_edge 4

/-- All generated blocks of `vfprintf`, in the order used by its image certificate. -/
theorem checked : SequenceExt (Fn.vfprintf.ir place_vfprintf) "vfprintf" 0 Fn.vfprintf.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.cons b19 (.cons b20 (.cons b21 (.cons b22 (.cons b23 (.cons b24 (.cons b25 (.cons b26 (.nil)))))))))))))))))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Vfprintf
