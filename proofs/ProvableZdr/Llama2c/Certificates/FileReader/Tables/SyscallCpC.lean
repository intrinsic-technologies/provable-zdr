import ProvableZdr.Llama2c.Certificates.FileReader.Block
import ProvableZdr.Llama2c.Img.Fn.__syscall_cp_c.Instrs

namespace ProvableZdr.Llama2c.Certificates.FileReader.Tables.SyscallCpC
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.FileReader.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : FileBlockCertificate (Fn.__syscall_cp_c.ir place___syscall_cp_c) "__syscall_cp_c" 0 (Fn.__syscall_cp_c.instrs_b0 place___syscall_cp_c) := by
  file_stack_block [0, 0, 0, 0, 0, 0, 0] ends file_neutral_edge 4

private theorem b1 : FileBlockCertificate (Fn.__syscall_cp_c.ir place___syscall_cp_c) "__syscall_cp_c" 1 (Fn.__syscall_cp_c.instrs_b1 place___syscall_cp_c) := by
  file_stack_block [0] ends file_neutral_edge 4

private theorem b2 : FileBlockCertificate (Fn.__syscall_cp_c.ir place___syscall_cp_c) "__syscall_cp_c" 2 (Fn.__syscall_cp_c.instrs_b2 place___syscall_cp_c) := by
  file_stack_block [0] ends file_return_edge 4 Fn.__syscall_cp_c.t_b2 place___syscall_cp_c slots 56

/-- All generated blocks of `__syscall_cp_c`, in the order used by its image certificate. -/
theorem checked : FileSequence (Fn.__syscall_cp_c.ir place___syscall_cp_c) "__syscall_cp_c" 0 Fn.__syscall_cp_c.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.nil)))

end ProvableZdr.Llama2c.Certificates.FileReader.Tables.SyscallCpC
