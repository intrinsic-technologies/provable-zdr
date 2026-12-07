import ProvableZdr.Llama2c.Certificates.FileReader.Block
import ProvableZdr.Llama2c.Img.Fn.__ftello_unlocked.Instrs

namespace ProvableZdr.Llama2c.Certificates.FileReader.Tables.FtelloUnlocked
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.FileReader.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : FileBlockCertificate (Fn.__ftello_unlocked.ir place___ftello_unlocked) "__ftello_unlocked" 0 (Fn.__ftello_unlocked.instrs_b0 place___ftello_unlocked) := by
  file_stack_block [0, 8, 8, 8, 8, 8] ends file_neutral_edge 55

private theorem b1 : FileBlockCertificate (Fn.__ftello_unlocked.ir place___ftello_unlocked) "__ftello_unlocked" 1 (Fn.__ftello_unlocked.instrs_b1 place___ftello_unlocked) := by
  file_stack_block [8, 8, 8, 8] ends file_neutral_edge 4

private theorem b2 : FileBlockCertificate (Fn.__ftello_unlocked.ir place___ftello_unlocked) "__ftello_unlocked" 2 (Fn.__ftello_unlocked.instrs_b2 place___ftello_unlocked) := by
  file_stack_block [8, 8, 8] ends file_switch_call_edge 4 Fn.__ftello_unlocked.t_b2 place___ftello_unlocked slots 60

private theorem b3 : FileBlockCertificate (Fn.__ftello_unlocked.ir place___ftello_unlocked) "__ftello_unlocked" 3 (Fn.__ftello_unlocked.instrs_b3 place___ftello_unlocked) := by
  file_stack_block [8, 8] ends file_neutral_edge 4

private theorem b4 : FileBlockCertificate (Fn.__ftello_unlocked.ir place___ftello_unlocked) "__ftello_unlocked" 4 (Fn.__ftello_unlocked.instrs_b4 place___ftello_unlocked) := by
  file_stack_block [8, 8, 8] ends file_neutral_edge 4

private theorem b5 : FileBlockCertificate (Fn.__ftello_unlocked.ir place___ftello_unlocked) "__ftello_unlocked" 5 (Fn.__ftello_unlocked.instrs_b5 place___ftello_unlocked) := by
  file_stack_block [8, 8, 8] ends file_neutral_edge 4

private theorem b6 : FileBlockCertificate (Fn.__ftello_unlocked.ir place___ftello_unlocked) "__ftello_unlocked" 6 (Fn.__ftello_unlocked.instrs_b6 place___ftello_unlocked) := by
  file_stack_block [8, 0] ends file_return_edge 56 Fn.__ftello_unlocked.t_b6 place___ftello_unlocked slots 59

private theorem b7 : FileBlockCertificate (Fn.__ftello_unlocked.ir place___ftello_unlocked) "__ftello_unlocked" 7 (Fn.__ftello_unlocked.instrs_b7 place___ftello_unlocked) := by
  file_stack_block [8, 8] ends file_neutral_edge 4

private theorem b8 : FileBlockCertificate (Fn.__ftello_unlocked.ir place___ftello_unlocked) "__ftello_unlocked" 8 (Fn.__ftello_unlocked.instrs_b8 place___ftello_unlocked) := by
  file_stack_block [8, 8, 8] ends file_neutral_edge 4

private theorem b9 : FileBlockCertificate (Fn.__ftello_unlocked.ir place___ftello_unlocked) "__ftello_unlocked" 9 (Fn.__ftello_unlocked.instrs_b9 place___ftello_unlocked) := by
  file_stack_block [8, 8, 8, 8] ends file_neutral_edge 4

/-- All generated blocks of `__ftello_unlocked`, in the order used by its image certificate. -/
theorem checked : FileSequence (Fn.__ftello_unlocked.ir place___ftello_unlocked) "__ftello_unlocked" 0 Fn.__ftello_unlocked.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.nil))))))))))

end ProvableZdr.Llama2c.Certificates.FileReader.Tables.FtelloUnlocked
