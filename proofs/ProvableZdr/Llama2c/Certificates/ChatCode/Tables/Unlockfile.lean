import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__unlockfile.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Unlockfile
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__unlockfile" 0 (Fn.__unlockfile.instrs_b0 place___unlockfile) := by
  chat_stack_block [0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b1 : BlockCertificate "__unlockfile" 1 (Fn.__unlockfile.instrs_b1 place___unlockfile) := by
  chat_stack_block [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "__unlockfile" 2 (Fn.__unlockfile.instrs_b2 place___unlockfile) := by
  chat_stack_block [0] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "__unlockfile" 3 (Fn.__unlockfile.instrs_b3 place___unlockfile) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "__unlockfile" 4 (Fn.__unlockfile.instrs_b4 place___unlockfile) := by
  chat_stack_block [0] ends chat_return_edge 4 Fn.__unlockfile.t_b4 place___unlockfile slots 56

private theorem b5 : BlockCertificate "__unlockfile" 5 (Fn.__unlockfile.instrs_b5 place___unlockfile) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "__unlockfile" 6 (Fn.__unlockfile.instrs_b6 place___unlockfile) := by
  chat_stack_block [0] ends chat_neutral_edge 4

private theorem b7 : BlockCertificate "__unlockfile" 7 (Fn.__unlockfile.instrs_b7 place___unlockfile) := by
  chat_stack_block [0] ends chat_return_edge 4 Fn.__unlockfile.t_b7 place___unlockfile slots 56

/-- All generated blocks of `__unlockfile`, in the order used by its image certificate. -/
theorem checked : Sequence "__unlockfile" 0 Fn.__unlockfile.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.nil))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Unlockfile
