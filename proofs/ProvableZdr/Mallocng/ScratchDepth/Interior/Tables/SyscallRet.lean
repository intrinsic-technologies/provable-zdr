import ProvableZdr.Mallocng.ScratchDepth.Interior.Sequence
import ProvableZdr.Llama2c.Img.Fn.__syscall_ret.Instrs

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.SyscallRet
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__syscall_ret" 0 (Fn.__syscall_ret.instrs_b0 place___syscall_ret) := by
  stack_block [0, 0] ends neutral_edge 4

private theorem b1 : BlockCertificate "__syscall_ret" 1 (Fn.__syscall_ret.instrs_b1 place___syscall_ret) := by
  stack_block [0, 0] ends return_edge 4 Fn.__syscall_ret.t_b1 place___syscall_ret slots 58 59

private theorem b2 : BlockCertificate "__syscall_ret" 2 (Fn.__syscall_ret.instrs_b2 place___syscall_ret) := by
  stack_block [0, 24, 24] ends call_edge 55 Fn.__syscall_ret.t_b2 place___syscall_ret using Img.code

private theorem b3 : BlockCertificate "__syscall_ret" 3 (Fn.__syscall_ret.instrs_b3 place___syscall_ret) := by
  stack_block [24, 24, 24, 24, 24, 0] ends return_edge 62 Fn.__syscall_ret.t_b3 place___syscall_ret slots 65 66

/-- All generated blocks of `__syscall_ret`, in the order used by its image certificate. -/
theorem checked : Sequence "__syscall_ret" 0 Fn.__syscall_ret.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.nil))))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.SyscallRet
