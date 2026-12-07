import ProvableZdr.Llama2c.Certificates.FileReader.Block
import ProvableZdr.Llama2c.Img.Fn.__unlist_locked_file.Instrs

namespace ProvableZdr.Llama2c.Certificates.FileReader.Tables.UnlistLockedFile
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.FileReader.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : FileBlockCertificate (Fn.__unlist_locked_file.ir place___unlist_locked_file) "__unlist_locked_file" 0 (Fn.__unlist_locked_file.instrs_b0 place___unlist_locked_file) := by
  file_stack_block [0] ends file_return_edge 4 Fn.__unlist_locked_file.t_b0 place___unlist_locked_file slots 56

/-- All generated blocks of `__unlist_locked_file`, in the order used by its image certificate. -/
theorem checked : FileSequence (Fn.__unlist_locked_file.ir place___unlist_locked_file) "__unlist_locked_file" 0 Fn.__unlist_locked_file.instrs_from0 :=
  .cons b0 (.nil)

end ProvableZdr.Llama2c.Certificates.FileReader.Tables.UnlistLockedFile
