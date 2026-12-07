import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.sn_write.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.SnWrite
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "sn_write" 0 (Fn.sn_write.instrs_b0 place_sn_write) := by
  chat_stack_block [0, 8, 8, 16, 24, 24, 32, 32, 40, 40] ends chat_neutral_edge 69

private theorem b1 : BlockCertificate "sn_write" 1 (Fn.sn_write.instrs_b1 place_sn_write) := by
  chat_stack_block [40, 40, 40, 40, 40, 40, 40, 40, 40] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "sn_write" 2 (Fn.sn_write.instrs_b2 place_sn_write) := by
  chat_stack_block [40, 40, 40, 40, 40] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "sn_write" 3 (Fn.sn_write.instrs_b3 place_sn_write) := by
  chat_stack_block [40, 40, 40, 40, 40, 40, 32, 24, 16, 8, 0] ends chat_return_edge 75 Fn.sn_write.t_b3 place_sn_write slots 78

private theorem b4 : BlockCertificate "sn_write" 4 (Fn.sn_write.instrs_b4 place_sn_write) := by
  chat_stack_block [40, 40] ends chat_call_edge 4 Fn.sn_write.t_b4 place_sn_write slots 57

private theorem b5 : BlockCertificate "sn_write" 5 (Fn.sn_write.instrs_b5 place_sn_write) := by
  chat_stack_block [40, 40, 40, 40, 40, 40, 40] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "sn_write" 6 (Fn.sn_write.instrs_b6 place_sn_write) := by
  chat_stack_block [40, 40, 40] ends chat_call_edge 4 Fn.sn_write.t_b6 place_sn_write slots 59

private theorem b7 : BlockCertificate "sn_write" 7 (Fn.sn_write.instrs_b7 place_sn_write) := by
  chat_stack_block [40, 40, 40, 40, 40] ends chat_neutral_edge 4

/-- All generated blocks of `sn_write`, in the order used by its image certificate. -/
theorem checked : Sequence "sn_write" 0 Fn.sn_write.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.nil))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.SnWrite
