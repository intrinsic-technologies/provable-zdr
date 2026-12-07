import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__ofl_lock.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.OflLock
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__ofl_lock" 0 (Fn.__ofl_lock.instrs_b0 place___ofl_lock) := by
  chat_stack_block [0, 8, 8] ends chat_call_edge 55 Fn.__ofl_lock.t_b0 place___ofl_lock slots 59

private theorem b1 : BlockCertificate "__ofl_lock" 1 (Fn.__ofl_lock.instrs_b1 place___ofl_lock) := by
  chat_stack_block [8, 8, 0] ends chat_return_edge 57 Fn.__ofl_lock.t_b1 place___ofl_lock slots 60

/-- All generated blocks of `__ofl_lock`, in the order used by its image certificate. -/
theorem checked : Sequence "__ofl_lock" 0 Fn.__ofl_lock.instrs_from0 :=
  .cons b0 (.cons b1 (.nil))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.OflLock
