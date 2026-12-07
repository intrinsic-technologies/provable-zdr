import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__shlim.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Shlim
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__shlim" 0 (Fn.__shlim.instrs_b0 place___shlim) := by
  chat_stack_block [0, 0, 0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b1 : BlockCertificate "__shlim" 1 (Fn.__shlim.instrs_b1 place___shlim) := by
  chat_stack_block [0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "__shlim" 2 (Fn.__shlim.instrs_b2 place___shlim) := by
  chat_stack_block [0, 0] ends chat_return_edge 4 Fn.__shlim.t_b2 place___shlim slots 57

/-- All generated blocks of `__shlim`, in the order used by its image certificate. -/
theorem checked : Sequence "__shlim" 0 Fn.__shlim.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.nil)))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Shlim
