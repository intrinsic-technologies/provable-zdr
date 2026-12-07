import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__shgetc.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Shgetc
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__shgetc" 0 (Fn.__shgetc.instrs_b0 place___shgetc) := by
  chat_stack_block [0, 8, 16, 16, 24, 24, 24, 24, 24, 24, 24, 24] ends chat_neutral_edge 61

private theorem b1 : BlockCertificate "__shgetc" 1 (Fn.__shgetc.instrs_b1 place___shgetc) := by
  chat_stack_block [24, 24] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "__shgetc" 2 (Fn.__shgetc.instrs_b2 place___shgetc) := by
  chat_stack_block [24, 24] ends chat_call_edge 4 Fn.__shgetc.t_b2 place___shgetc slots 57

private theorem b3 : BlockCertificate "__shgetc" 3 (Fn.__shgetc.instrs_b3 place___shgetc) := by
  chat_stack_block [24, 24, 24, 24] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "__shgetc" 4 (Fn.__shgetc.instrs_b4 place___shgetc) := by
  chat_stack_block [24, 24, 24, 24, 24] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "__shgetc" 5 (Fn.__shgetc.instrs_b5 place___shgetc) := by
  chat_stack_block [24, 24, 24, 24, 24, 24] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "__shgetc" 6 (Fn.__shgetc.instrs_b6 place___shgetc) := by
  chat_stack_block [24, 24, 24, 24, 24, 24, 24] ends chat_neutral_edge 4

private theorem b7 : BlockCertificate "__shgetc" 7 (Fn.__shgetc.instrs_b7 place___shgetc) := by
  chat_stack_block [24] ends chat_neutral_edge 4

private theorem b8 : BlockCertificate "__shgetc" 8 (Fn.__shgetc.instrs_b8 place___shgetc) := by
  chat_stack_block [24, 16, 8, 0] ends chat_return_edge 61 Fn.__shgetc.t_b8 place___shgetc slots 64

private theorem b9 : BlockCertificate "__shgetc" 9 (Fn.__shgetc.instrs_b9 place___shgetc) := by
  chat_stack_block [24, 24, 24, 24, 24, 24, 24] ends chat_neutral_edge 4

/-- All generated blocks of `__shgetc`, in the order used by its image certificate. -/
theorem checked : Sequence "__shgetc" 0 Fn.__shgetc.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.nil))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Shgetc
