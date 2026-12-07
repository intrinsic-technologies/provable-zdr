import ProvableZdr.Llama2c.Certificates.FileReader.Block
import ProvableZdr.Llama2c.Img.Fn.__syscall_cp.Instrs

namespace ProvableZdr.Llama2c.Certificates.FileReader.Tables.SyscallCp
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.FileReader.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : FileBlockCertificate (Fn.__syscall_cp.ir place___syscall_cp) "__syscall_cp" 0 (Fn.__syscall_cp.instrs_b0 place___syscall_cp) := by
  file_stack_block [0] ends file_neutral_edge 4

/-- All generated blocks of `__syscall_cp`, in the order used by its image certificate. -/
theorem checked : FileSequence (Fn.__syscall_cp.ir place___syscall_cp) "__syscall_cp" 0 Fn.__syscall_cp.instrs_from0 :=
  .cons b0 (.nil)

end ProvableZdr.Llama2c.Certificates.FileReader.Tables.SyscallCp
