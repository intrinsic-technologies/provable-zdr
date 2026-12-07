import ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt
import ProvableZdr.Llama2c.Img.Fn.trinkle.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Trinkle
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge ProvableZdr.Llama2c.Certificates.ChatCode.RexEdge ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificateExt (Fn.trinkle.ir place_trinkle) "trinkle" 0 (Fn.trinkle.instrs_b0 place_trinkle) := by
  chat_stack_block_ext [0, 8, 16, 24, 24, 32, 32, 40, 40, 48, 1048, 1048] ends chat_neutral_edge 73

private theorem b1 : BlockCertificateExt (Fn.trinkle.ir place_trinkle) "trinkle" 1 (Fn.trinkle.instrs_b1 place_trinkle) := by
  chat_stack_block_ext [1048, 1048, 1048, 1048, 1048, 1048, 1048, 1048, 1048, 1048, 1048, 1048] ends chat_neutral_edge 4

private theorem b2 : BlockCertificateExt (Fn.trinkle.ir place_trinkle) "trinkle" 2 (Fn.trinkle.instrs_b2 place_trinkle) := by
  chat_stack_block_ext [1048, 1048, 1048, 1048, 1048, 1048, 1048, 1048, 1048, 1048, 1048, 1048] ends chat_neutral_edge 4

private theorem b3 : BlockCertificateExt (Fn.trinkle.ir place_trinkle) "trinkle" 3 (Fn.trinkle.instrs_b3 place_trinkle) := by
  chat_stack_block_ext [1048, 1048, 1048] ends chat_neutral_edge 4

private theorem b4 : BlockCertificateExt (Fn.trinkle.ir place_trinkle) "trinkle" 4 (Fn.trinkle.instrs_b4 place_trinkle) := by
  chat_stack_block_ext [1048, 1048, 1048] ends chat_neutral_edge 4

private theorem b5 : BlockCertificateExt (Fn.trinkle.ir place_trinkle) "trinkle" 5 (Fn.trinkle.instrs_b5 place_trinkle) := by
  chat_stack_block_ext [1048, 1048, 1048, 1048, 1048, 1048, 1048, 1048, 1048, 1048, 1048] ends chat_switch_call_edge 4 Fn.trinkle.t_b5 place_trinkle slots 75

private theorem b6 : BlockCertificateExt (Fn.trinkle.ir place_trinkle) "trinkle" 6 (Fn.trinkle.instrs_b6 place_trinkle) := by
  chat_stack_block_ext [1048, 1048] ends chat_neutral_edge 4

private theorem b7 : BlockCertificateExt (Fn.trinkle.ir place_trinkle) "trinkle" 7 (Fn.trinkle.instrs_b7 place_trinkle) := by
  chat_stack_block_ext [1048, 1048] ends chat_neutral_edge 4

private theorem b8 : BlockCertificateExt (Fn.trinkle.ir place_trinkle) "trinkle" 8 (Fn.trinkle.instrs_b8 place_trinkle) := by
  chat_stack_block_ext [1048, 1048] ends chat_neutral_edge 4

private theorem b9 : BlockCertificateExt (Fn.trinkle.ir place_trinkle) "trinkle" 9 (Fn.trinkle.instrs_b9 place_trinkle) := by
  chat_stack_block_ext [1048, 1048, 1048, 1048, 1048, 1048, 1048, 1048, 1048, 1048, 1048] ends chat_switch_call_edge 4 Fn.trinkle.t_b9 place_trinkle slots 76

private theorem b10 : BlockCertificateExt (Fn.trinkle.ir place_trinkle) "trinkle" 10 (Fn.trinkle.instrs_b10 place_trinkle) := by
  chat_stack_block_ext [1048, 1048] ends chat_neutral_edge 4

private theorem b11 : BlockCertificateExt (Fn.trinkle.ir place_trinkle) "trinkle" 11 (Fn.trinkle.instrs_b11 place_trinkle) := by
  chat_stack_block_ext [1048, 1048, 1048, 1048, 1048] ends chat_switch_call_edge 4 Fn.trinkle.t_b11 place_trinkle slots 64

private theorem b12 : BlockCertificateExt (Fn.trinkle.ir place_trinkle) "trinkle" 12 (Fn.trinkle.instrs_b12 place_trinkle) := by
  chat_stack_block_ext [1048, 1048] ends chat_neutral_edge 4

private theorem b13 : BlockCertificateExt (Fn.trinkle.ir place_trinkle) "trinkle" 13 (Fn.trinkle.instrs_b13 place_trinkle) := by
  chat_stack_block_ext [1048, 1048, 1048, 1048, 1048, 1048, 1048] ends chat_neutral_edge 4

private theorem b14 : BlockCertificateExt (Fn.trinkle.ir place_trinkle) "trinkle" 14 (Fn.trinkle.instrs_b14 place_trinkle) := by
  chat_stack_block_ext [1048, 1048, 1048, 1048, 1048, 1048] ends chat_neutral_edge 4

private theorem b15 : BlockCertificateExt (Fn.trinkle.ir place_trinkle) "trinkle" 15 (Fn.trinkle.instrs_b15 place_trinkle) := by
  chat_stack_block_ext [1048, 1048, 1048] ends chat_neutral_edge 4

private theorem b16 : BlockCertificateExt (Fn.trinkle.ir place_trinkle) "trinkle" 16 (Fn.trinkle.instrs_b16 place_trinkle) := by
  chat_stack_block_ext [1048, 1048, 1048, 1048, 1048, 1048, 1048, 1048, 1048] ends chat_neutral_edge 4

private theorem b17 : BlockCertificateExt (Fn.trinkle.ir place_trinkle) "trinkle" 17 (Fn.trinkle.instrs_b17 place_trinkle) := by
  chat_stack_block_ext [1048, 1048] ends chat_neutral_edge 4

private theorem b18 : BlockCertificateExt (Fn.trinkle.ir place_trinkle) "trinkle" 18 (Fn.trinkle.instrs_b18 place_trinkle) := by
  chat_stack_block_ext [1048, 1048] ends chat_neutral_edge 4

private theorem b19 : BlockCertificateExt (Fn.trinkle.ir place_trinkle) "trinkle" 19 (Fn.trinkle.instrs_b19 place_trinkle) := by
  chat_stack_block_ext [1048, 1048] ends chat_neutral_edge 4

private theorem b20 : BlockCertificateExt (Fn.trinkle.ir place_trinkle) "trinkle" 20 (Fn.trinkle.instrs_b20 place_trinkle) := by
  chat_stack_block_ext [1048, 48, 40, 32, 24, 16, 8, 0] ends chat_return_edge 73 Fn.trinkle.t_b20 place_trinkle slots 76

private theorem b21 : BlockCertificateExt (Fn.trinkle.ir place_trinkle) "trinkle" 21 (Fn.trinkle.instrs_b21 place_trinkle) := by
  chat_stack_block_ext [1048, 1048] ends chat_neutral_edge 4

private theorem b22 : BlockCertificateExt (Fn.trinkle.ir place_trinkle) "trinkle" 22 (Fn.trinkle.instrs_b22 place_trinkle) := by
  chat_stack_block_ext [1048, 1048, 1048, 1048] ends chat_call_edge 4 Fn.trinkle.t_b22 place_trinkle slots 61

private theorem b23 : BlockCertificateExt (Fn.trinkle.ir place_trinkle) "trinkle" 23 (Fn.trinkle.instrs_b23 place_trinkle) := by
  chat_stack_block_ext [1048, 1048, 1048, 1048, 1048, 1048, 1048, 48, 40, 32, 24, 16, 8, 0] ends chat_neutral_edge 85

/-- All generated blocks of `trinkle`, in the order used by its image certificate. -/
theorem checked : SequenceExt (Fn.trinkle.ir place_trinkle) "trinkle" 0 Fn.trinkle.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.cons b19 (.cons b20 (.cons b21 (.cons b22 (.cons b23 (.nil))))))))))))))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Trinkle
