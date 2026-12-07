import ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt
import ProvableZdr.Llama2c.Img.Fn.sift.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Sift
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge ProvableZdr.Llama2c.Certificates.ChatCode.RexEdge ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificateExt (Fn.sift.ir place_sift) "sift" 0 (Fn.sift.instrs_b0 place_sift) := by
  chat_stack_block_ext [0, 8, 16, 16, 24, 24, 32, 40, 40, 48, 48] ends chat_sub_edge 71 Fn.sift.t_b0 place_sift delta 0x3c8 slots 75

private theorem b1 : BlockCertificateExt (Fn.sift.ir place_sift) "sift" 1 (Fn.sift.instrs_b1 place_sift) := by
  chat_stack_block_ext [1016, 1016, 1016, 1016, 1016, 1016, 1016, 1016, 1016, 1016] ends chat_neutral_edge 4

private theorem b2 : BlockCertificateExt (Fn.sift.ir place_sift) "sift" 2 (Fn.sift.instrs_b2 place_sift) := by
  chat_stack_block_ext [1016, 1016, 1016, 1016] ends chat_switch_call_edge 4 Fn.sift.t_b2 place_sift slots 62

private theorem b3 : BlockCertificateExt (Fn.sift.ir place_sift) "sift" 3 (Fn.sift.instrs_b3 place_sift) := by
  chat_stack_block_ext [1016, 1016] ends chat_neutral_edge 4

private theorem b4 : BlockCertificateExt (Fn.sift.ir place_sift) "sift" 4 (Fn.sift.instrs_b4 place_sift) := by
  chat_stack_block_ext [1016] ends chat_neutral_edge 4

private theorem b5 : BlockCertificateExt (Fn.sift.ir place_sift) "sift" 5 (Fn.sift.instrs_b5 place_sift) := by
  chat_stack_block_ext [1016, 1016, 1016] ends chat_neutral_edge 4

private theorem b6 : BlockCertificateExt (Fn.sift.ir place_sift) "sift" 6 (Fn.sift.instrs_b6 place_sift) := by
  chat_stack_block_ext [1016, 1016] ends chat_neutral_edge 4

private theorem b7 : BlockCertificateExt (Fn.sift.ir place_sift) "sift" 7 (Fn.sift.instrs_b7 place_sift) := by
  chat_stack_block_ext [1016, 1016, 1016, 1016, 1016, 1016, 1016, 1016, 1016, 1016] ends chat_switch_call_edge 4 Fn.sift.t_b7 place_sift slots 74

private theorem b8 : BlockCertificateExt (Fn.sift.ir place_sift) "sift" 8 (Fn.sift.instrs_b8 place_sift) := by
  chat_stack_block_ext [1016, 1016] ends chat_neutral_edge 4

private theorem b9 : BlockCertificateExt (Fn.sift.ir place_sift) "sift" 9 (Fn.sift.instrs_b9 place_sift) := by
  chat_stack_block_ext [1016, 1016, 1016, 1016] ends chat_switch_call_edge 4 Fn.sift.t_b9 place_sift slots 62

private theorem b10 : BlockCertificateExt (Fn.sift.ir place_sift) "sift" 10 (Fn.sift.instrs_b10 place_sift) := by
  chat_stack_block_ext [1016, 1016] ends chat_neutral_edge 4

private theorem b11 : BlockCertificateExt (Fn.sift.ir place_sift) "sift" 11 (Fn.sift.instrs_b11 place_sift) := by
  chat_stack_block_ext [1016, 1016, 1016, 1016] ends chat_call_edge 4 Fn.sift.t_b11 place_sift slots 61

private theorem b12 : BlockCertificateExt (Fn.sift.ir place_sift) "sift" 12 (Fn.sift.instrs_b12 place_sift) := by
  chat_stack_block_ext [1016, 48, 40, 32, 24, 16, 8, 0] ends chat_return_edge 73 Fn.sift.t_b12 place_sift slots 76

private theorem b13 : BlockCertificateExt (Fn.sift.ir place_sift) "sift" 13 (Fn.sift.instrs_b13 place_sift) := by
  chat_stack_block_ext [1016, 1016, 1016] ends chat_neutral_edge 4

/-- All generated blocks of `sift`, in the order used by its image certificate. -/
theorem checked : SequenceExt (Fn.sift.ir place_sift) "sift" 0 Fn.sift.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.nil))))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Sift
