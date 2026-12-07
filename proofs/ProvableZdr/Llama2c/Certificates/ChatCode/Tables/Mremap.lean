import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__mremap.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Mremap
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__mremap" 0 (Fn.__mremap.instrs_b0 place___mremap) := by
  chat_stack_block [0, 0, 8, 120, 120, 120] ends chat_neutral_edge 59

private theorem b1 : BlockCertificate "__mremap" 1 (Fn.__mremap.instrs_b1 place___mremap) := by
  chat_stack_block [120, 120, 120, 120] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "__mremap" 2 (Fn.__mremap.instrs_b2 place___mremap) := by
  chat_stack_block [120, 120] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "__mremap" 3 (Fn.__mremap.instrs_b3 place___mremap) := by
  chat_stack_block [120] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "__mremap" 4 (Fn.__mremap.instrs_b4 place___mremap) := by
  chat_stack_block [120, 120] ends chat_call_edge 4 Fn.__mremap.t_b4 place___mremap slots 57

private theorem b5 : BlockCertificate "__mremap" 5 (Fn.__mremap.instrs_b5 place___mremap) := by
  chat_stack_block [120, 8, 0] ends chat_return_edge 58 Fn.__mremap.t_b5 place___mremap slots 61

private theorem b6 : BlockCertificate "__mremap" 6 (Fn.__mremap.instrs_b6 place___mremap) := by
  chat_stack_block [120] ends chat_call_edge 4 Fn.__mremap.t_b6 place___mremap slots 55

private theorem b7 : BlockCertificate "__mremap" 7 (Fn.__mremap.instrs_b7 place___mremap) := by
  chat_stack_block [120, 120, 120] ends chat_neutral_edge 4

private theorem b8 : BlockCertificate "__mremap" 8 (Fn.__mremap.instrs_b8 place___mremap) := by
  chat_stack_block [120, 120, 120, 120] ends chat_call_edge 4 Fn.__mremap.t_b8 place___mremap slots 58

private theorem b9 : BlockCertificate "__mremap" 9 (Fn.__mremap.instrs_b9 place___mremap) := by
  chat_stack_block [120, 120, 120, 120, 120, 120, 120, 120, 120, 120] ends chat_neutral_edge 4

/-- All generated blocks of `__mremap`, in the order used by its image certificate. -/
theorem checked : Sequence "__mremap" 0 Fn.__mremap.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.nil))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Mremap
