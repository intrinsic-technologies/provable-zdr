import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__libc_exit_fini.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.LibcExitFini
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__libc_exit_fini" 0 (Fn.__libc_exit_fini.instrs_b0 place___libc_exit_fini) := by
  chat_stack_block [0, 8, 16, 24, 24, 24] ends chat_neutral_edge 59

private theorem b1 : BlockCertificate "__libc_exit_fini" 1 (Fn.__libc_exit_fini.instrs_b1 place___libc_exit_fini) := by
  chat_stack_block [24, 24, 24] ends chat_switch_call_edge 4 Fn.__libc_exit_fini.t_b1 place___libc_exit_fini slots 60

private theorem b2 : BlockCertificate "__libc_exit_fini" 2 (Fn.__libc_exit_fini.instrs_b2 place___libc_exit_fini) := by
  chat_stack_block [24, 24] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "__libc_exit_fini" 3 (Fn.__libc_exit_fini.instrs_b3 place___libc_exit_fini) := by
  chat_stack_block [24, 16, 16, 8, 0] ends chat_neutral_edge 63

/-- All generated blocks of `__libc_exit_fini`, in the order used by its image certificate. -/
theorem checked : Sequence "__libc_exit_fini" 0 Fn.__libc_exit_fini.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.nil))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.LibcExitFini
