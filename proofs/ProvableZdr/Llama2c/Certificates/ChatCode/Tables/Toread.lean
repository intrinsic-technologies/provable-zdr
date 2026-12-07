import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__toread.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Toread
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__toread" 0 (Fn.__toread.instrs_b0 place___toread) := by
  chat_stack_block [0, 0, 8, 8, 8, 8, 8, 8, 8] ends chat_neutral_edge 57

private theorem b1 : BlockCertificate "__toread" 1 (Fn.__toread.instrs_b1 place___toread) := by
  chat_stack_block [8, 8, 8] ends chat_switch_call_edge 4 Fn.__toread.t_b1 place___toread slots 60

private theorem b2 : BlockCertificate "__toread" 2 (Fn.__toread.instrs_b2 place___toread) := by
  chat_stack_block [8, 8, 8, 8, 8, 8] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "__toread" 3 (Fn.__toread.instrs_b3 place___toread) := by
  chat_stack_block [8, 8, 8, 8, 8, 8, 8, 8] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "__toread" 4 (Fn.__toread.instrs_b4 place___toread) := by
  chat_stack_block [8, 0] ends chat_return_edge 56 Fn.__toread.t_b4 place___toread slots 59

private theorem b5 : BlockCertificate "__toread" 5 (Fn.__toread.instrs_b5 place___toread) := by
  chat_stack_block [8, 8, 8, 8] ends chat_neutral_edge 4

/-- All generated blocks of `__toread`, in the order used by its image certificate. -/
theorem checked : Sequence "__toread" 0 Fn.__toread.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.nil))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Toread
