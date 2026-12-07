import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.expf.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Expf
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "expf" 0 (Fn.expf.instrs_b0 place_expf) := by
  chat_stack_block [0, 0, 0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b1 : BlockCertificate "expf" 1 (Fn.expf.instrs_b1 place_expf) := by
  chat_stack_block [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "expf" 2 (Fn.expf.instrs_b2 place_expf) := by
  chat_stack_block [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ends chat_return_edge 4 Fn.expf.t_b2 place_expf slots 87

private theorem b3 : BlockCertificate "expf" 3 (Fn.expf.instrs_b3 place_expf) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "expf" 4 (Fn.expf.instrs_b4 place_expf) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "expf" 5 (Fn.expf.instrs_b5 place_expf) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "expf" 6 (Fn.expf.instrs_b6 place_expf) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b7 : BlockCertificate "expf" 7 (Fn.expf.instrs_b7 place_expf) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b8 : BlockCertificate "expf" 8 (Fn.expf.instrs_b8 place_expf) := by
  chat_stack_block [0, 0] ends chat_return_edge 4 Fn.expf.t_b8 place_expf slots 59

private theorem b9 : BlockCertificate "expf" 9 (Fn.expf.instrs_b9 place_expf) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b10 : BlockCertificate "expf" 10 (Fn.expf.instrs_b10 place_expf) := by
  chat_stack_block [0, 0] ends chat_return_edge 4 Fn.expf.t_b10 place_expf slots 58

/-- All generated blocks of `expf`, in the order used by its image certificate. -/
theorem checked : Sequence "expf" 0 Fn.expf.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.nil)))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Expf
