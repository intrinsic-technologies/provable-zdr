import ProvableZdr.Llama2c.Certificates.FileReader.Block
import ProvableZdr.Llama2c.Img.Fn.__fmodeflags.Instrs

namespace ProvableZdr.Llama2c.Certificates.FileReader.Tables.Fmodeflags
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.FileReader.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : FileBlockCertificate (Fn.__fmodeflags.ir place___fmodeflags) "__fmodeflags" 0 (Fn.__fmodeflags.instrs_b0 place___fmodeflags) := by
  file_stack_block [0, 8, 8, 8, 16, 16, 24] ends file_call_edge 65 Fn.__fmodeflags.t_b0 place___fmodeflags slots 67

private theorem b1 : FileBlockCertificate (Fn.__fmodeflags.ir place___fmodeflags) "__fmodeflags" 1 (Fn.__fmodeflags.instrs_b1 place___fmodeflags) := by
  file_stack_block [24, 24] ends file_neutral_edge 4

private theorem b2 : FileBlockCertificate (Fn.__fmodeflags.ir place___fmodeflags) "__fmodeflags" 2 (Fn.__fmodeflags.instrs_b2 place___fmodeflags) := by
  file_stack_block [24, 24, 24] ends file_call_edge 4 Fn.__fmodeflags.t_b2 place___fmodeflags slots 59

private theorem b3 : FileBlockCertificate (Fn.__fmodeflags.ir place___fmodeflags) "__fmodeflags" 3 (Fn.__fmodeflags.instrs_b3 place___fmodeflags) := by
  file_stack_block [24, 24, 24, 24, 24, 24, 24, 24] ends file_call_edge 4 Fn.__fmodeflags.t_b3 place___fmodeflags slots 69

private theorem b4 : FileBlockCertificate (Fn.__fmodeflags.ir place___fmodeflags) "__fmodeflags" 4 (Fn.__fmodeflags.instrs_b4 place___fmodeflags) := by
  file_stack_block [24, 24, 24, 24, 24, 24, 24, 24] ends file_neutral_edge 4

private theorem b5 : FileBlockCertificate (Fn.__fmodeflags.ir place___fmodeflags) "__fmodeflags" 5 (Fn.__fmodeflags.instrs_b5 place___fmodeflags) := by
  file_stack_block [24, 24] ends file_neutral_edge 4

private theorem b6 : FileBlockCertificate (Fn.__fmodeflags.ir place___fmodeflags) "__fmodeflags" 6 (Fn.__fmodeflags.instrs_b6 place___fmodeflags) := by
  file_stack_block [24] ends file_neutral_edge 4

private theorem b7 : FileBlockCertificate (Fn.__fmodeflags.ir place___fmodeflags) "__fmodeflags" 7 (Fn.__fmodeflags.instrs_b7 place___fmodeflags) := by
  file_stack_block [24, 16, 16, 8, 0] ends file_return_edge 63 Fn.__fmodeflags.t_b7 place___fmodeflags slots 66

private theorem b8 : FileBlockCertificate (Fn.__fmodeflags.ir place___fmodeflags) "__fmodeflags" 8 (Fn.__fmodeflags.instrs_b8 place___fmodeflags) := by
  file_stack_block [24, 24, 24, 24] ends file_neutral_edge 4

private theorem b9 : FileBlockCertificate (Fn.__fmodeflags.ir place___fmodeflags) "__fmodeflags" 9 (Fn.__fmodeflags.instrs_b9 place___fmodeflags) := by
  file_stack_block [24, 24, 24, 24, 24, 24] ends file_neutral_edge 4

/-- All generated blocks of `__fmodeflags`, in the order used by its image certificate. -/
theorem checked : FileSequence (Fn.__fmodeflags.ir place___fmodeflags) "__fmodeflags" 0 Fn.__fmodeflags.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.nil))))))))))

end ProvableZdr.Llama2c.Certificates.FileReader.Tables.Fmodeflags
