import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2f.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.RemPio2f
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__rem_pio2f" 0 (Fn.__rem_pio2f.instrs_b0 place___rem_pio2f) := by
  chat_stack_block [0, 8, 8, 16, 16, 16, 16, 40, 40] ends chat_neutral_edge 67

private theorem b1 : BlockCertificate "__rem_pio2f" 1 (Fn.__rem_pio2f.instrs_b1 place___rem_pio2f) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "__rem_pio2f" 2 (Fn.__rem_pio2f.instrs_b2 place___rem_pio2f) := by
  chat_stack_block [40, 40, 40] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "__rem_pio2f" 3 (Fn.__rem_pio2f.instrs_b3 place___rem_pio2f) := by
  chat_stack_block [40, 40, 16, 8, 0] ends chat_return_edge 62 Fn.__rem_pio2f.t_b3 place___rem_pio2f slots 65

private theorem b4 : BlockCertificate "__rem_pio2f" 4 (Fn.__rem_pio2f.instrs_b4 place___rem_pio2f) := by
  chat_stack_block [40, 40, 40, 40, 40, 40, 40, 40, 40, 40] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "__rem_pio2f" 5 (Fn.__rem_pio2f.instrs_b5 place___rem_pio2f) := by
  chat_stack_block [40, 40, 40, 40, 40, 40, 40, 40, 40] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "__rem_pio2f" 6 (Fn.__rem_pio2f.instrs_b6 place___rem_pio2f) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

private theorem b7 : BlockCertificate "__rem_pio2f" 7 (Fn.__rem_pio2f.instrs_b7 place___rem_pio2f) := by
  chat_stack_block [40, 40, 40] ends chat_neutral_edge 4

private theorem b8 : BlockCertificate "__rem_pio2f" 8 (Fn.__rem_pio2f.instrs_b8 place___rem_pio2f) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

private theorem b9 : BlockCertificate "__rem_pio2f" 9 (Fn.__rem_pio2f.instrs_b9 place___rem_pio2f) := by
  chat_stack_block [40, 40, 40, 40, 40, 40] ends chat_neutral_edge 4

private theorem b10 : BlockCertificate "__rem_pio2f" 10 (Fn.__rem_pio2f.instrs_b10 place___rem_pio2f) := by
  chat_stack_block [40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40] ends chat_call_edge 4 Fn.__rem_pio2f.t_b10 place___rem_pio2f slots 83

private theorem b11 : BlockCertificate "__rem_pio2f" 11 (Fn.__rem_pio2f.instrs_b11 place___rem_pio2f) := by
  chat_stack_block [40, 40, 40] ends chat_neutral_edge 4

private theorem b12 : BlockCertificate "__rem_pio2f" 12 (Fn.__rem_pio2f.instrs_b12 place___rem_pio2f) := by
  chat_stack_block [40, 40, 40] ends chat_neutral_edge 4

/-- All generated blocks of `__rem_pio2f`, in the order used by its image certificate. -/
theorem checked : Sequence "__rem_pio2f" 0 Fn.__rem_pio2f.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.nil)))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.RemPio2f
