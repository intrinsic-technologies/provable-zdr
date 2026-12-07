import ProvableZdr.Llama2c.Certificates.FileReader.Block
import ProvableZdr.Llama2c.Img.Fn.__fseeko_unlocked.Instrs

namespace ProvableZdr.Llama2c.Certificates.FileReader.Tables.FseekoUnlocked
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.FileReader.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : FileBlockCertificate (Fn.__fseeko_unlocked.ir place___fseeko_unlocked) "__fseeko_unlocked" 0 (Fn.__fseeko_unlocked.instrs_b0 place___fseeko_unlocked) := by
  file_stack_block [0, 8, 16, 24, 24] ends file_neutral_edge 59

private theorem b1 : FileBlockCertificate (Fn.__fseeko_unlocked.ir place___fseeko_unlocked) "__fseeko_unlocked" 1 (Fn.__fseeko_unlocked.instrs_b1 place___fseeko_unlocked) := by
  file_stack_block [24, 24, 24, 24, 24] ends file_neutral_edge 4

private theorem b2 : FileBlockCertificate (Fn.__fseeko_unlocked.ir place___fseeko_unlocked) "__fseeko_unlocked" 2 (Fn.__fseeko_unlocked.instrs_b2 place___fseeko_unlocked) := by
  file_stack_block [24, 24, 24] ends file_neutral_edge 4

private theorem b3 : FileBlockCertificate (Fn.__fseeko_unlocked.ir place___fseeko_unlocked) "__fseeko_unlocked" 3 (Fn.__fseeko_unlocked.instrs_b3 place___fseeko_unlocked) := by
  file_stack_block [24, 24, 24, 24] ends file_switch_call_edge 4 Fn.__fseeko_unlocked.t_b3 place___fseeko_unlocked slots 62

private theorem b4 : FileBlockCertificate (Fn.__fseeko_unlocked.ir place___fseeko_unlocked) "__fseeko_unlocked" 4 (Fn.__fseeko_unlocked.instrs_b4 place___fseeko_unlocked) := by
  file_stack_block [24, 24] ends file_neutral_edge 4

private theorem b5 : FileBlockCertificate (Fn.__fseeko_unlocked.ir place___fseeko_unlocked) "__fseeko_unlocked" 5 (Fn.__fseeko_unlocked.instrs_b5 place___fseeko_unlocked) := by
  file_stack_block [24, 24, 24, 24, 24, 24, 24] ends file_switch_call_edge 4 Fn.__fseeko_unlocked.t_b5 place___fseeko_unlocked slots 66

private theorem b6 : FileBlockCertificate (Fn.__fseeko_unlocked.ir place___fseeko_unlocked) "__fseeko_unlocked" 6 (Fn.__fseeko_unlocked.instrs_b6 place___fseeko_unlocked) := by
  file_stack_block [24, 24, 24] ends file_neutral_edge 4

private theorem b7 : FileBlockCertificate (Fn.__fseeko_unlocked.ir place___fseeko_unlocked) "__fseeko_unlocked" 7 (Fn.__fseeko_unlocked.instrs_b7 place___fseeko_unlocked) := by
  file_stack_block [24, 24, 24] ends file_neutral_edge 4

private theorem b8 : FileBlockCertificate (Fn.__fseeko_unlocked.ir place___fseeko_unlocked) "__fseeko_unlocked" 8 (Fn.__fseeko_unlocked.instrs_b8 place___fseeko_unlocked) := by
  file_stack_block [24, 16, 8, 0] ends file_return_edge 62 Fn.__fseeko_unlocked.t_b8 place___fseeko_unlocked slots 65

private theorem b9 : FileBlockCertificate (Fn.__fseeko_unlocked.ir place___fseeko_unlocked) "__fseeko_unlocked" 9 (Fn.__fseeko_unlocked.instrs_b9 place___fseeko_unlocked) := by
  file_stack_block [24] ends file_call_edge 4 Fn.__fseeko_unlocked.t_b9 place___fseeko_unlocked slots 55

private theorem b10 : FileBlockCertificate (Fn.__fseeko_unlocked.ir place___fseeko_unlocked) "__fseeko_unlocked" 10 (Fn.__fseeko_unlocked.instrs_b10 place___fseeko_unlocked) := by
  file_stack_block [24] ends file_neutral_edge 4

private theorem b11 : FileBlockCertificate (Fn.__fseeko_unlocked.ir place___fseeko_unlocked) "__fseeko_unlocked" 11 (Fn.__fseeko_unlocked.instrs_b11 place___fseeko_unlocked) := by
  file_stack_block [24, 24] ends file_neutral_edge 4

private theorem b12 : FileBlockCertificate (Fn.__fseeko_unlocked.ir place___fseeko_unlocked) "__fseeko_unlocked" 12 (Fn.__fseeko_unlocked.instrs_b12 place___fseeko_unlocked) := by
  file_stack_block [24, 24, 24] ends file_neutral_edge 4

private theorem b13 : FileBlockCertificate (Fn.__fseeko_unlocked.ir place___fseeko_unlocked) "__fseeko_unlocked" 13 (Fn.__fseeko_unlocked.instrs_b13 place___fseeko_unlocked) := by
  file_stack_block [24, 24, 24] ends file_neutral_edge 4

/-- All generated blocks of `__fseeko_unlocked`, in the order used by its image certificate. -/
theorem checked : FileSequence (Fn.__fseeko_unlocked.ir place___fseeko_unlocked) "__fseeko_unlocked" 0 Fn.__fseeko_unlocked.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.nil))))))))))))))

end ProvableZdr.Llama2c.Certificates.FileReader.Tables.FseekoUnlocked
