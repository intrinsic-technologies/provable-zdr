import ProvableZdr.Llama2c.Certificates.FileReader.Block
import ProvableZdr.Llama2c.Img.Fn.fopen.Instrs

namespace ProvableZdr.Llama2c.Certificates.FileReader.Tables.Fopen
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.FileReader.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : FileBlockCertificate (Fn.fopen.ir place_fopen) "fopen" 0 (Fn.fopen.instrs_b0 place_fopen) := by
  file_stack_block [0, 8, 16, 24, 24, 24, 32, 32, 40, 40] ends file_call_edge 69 Fn.fopen.t_b0 place_fopen slots 73

private theorem b1 : FileBlockCertificate (Fn.fopen.ir place_fopen) "fopen" 1 (Fn.fopen.instrs_b1 place_fopen) := by
  file_stack_block [40, 40] ends file_neutral_edge 4

private theorem b2 : FileBlockCertificate (Fn.fopen.ir place_fopen) "fopen" 2 (Fn.fopen.instrs_b2 place_fopen) := by
  file_stack_block [40, 40, 40] ends file_call_edge 4 Fn.fopen.t_b2 place_fopen slots 59

private theorem b3 : FileBlockCertificate (Fn.fopen.ir place_fopen) "fopen" 3 (Fn.fopen.instrs_b3 place_fopen) := by
  file_stack_block [40, 40, 40, 40, 40, 40, 40] ends file_neutral_edge 4

private theorem b4 : FileBlockCertificate (Fn.fopen.ir place_fopen) "fopen" 4 (Fn.fopen.instrs_b4 place_fopen) := by
  file_stack_block [40] ends file_neutral_edge 4

private theorem b5 : FileBlockCertificate (Fn.fopen.ir place_fopen) "fopen" 5 (Fn.fopen.instrs_b5 place_fopen) := by
  file_stack_block [40, 40] ends file_call_edge 4 Fn.fopen.t_b5 place_fopen slots 57

private theorem b6 : FileBlockCertificate (Fn.fopen.ir place_fopen) "fopen" 6 (Fn.fopen.instrs_b6 place_fopen) := by
  file_stack_block [40, 40, 40, 40] ends file_neutral_edge 4

private theorem b7 : FileBlockCertificate (Fn.fopen.ir place_fopen) "fopen" 7 (Fn.fopen.instrs_b7 place_fopen) := by
  file_stack_block [40, 40] ends file_neutral_edge 4

private theorem b8 : FileBlockCertificate (Fn.fopen.ir place_fopen) "fopen" 8 (Fn.fopen.instrs_b8 place_fopen) := by
  file_stack_block [40, 40, 40, 40] ends file_neutral_edge 4

private theorem b9 : FileBlockCertificate (Fn.fopen.ir place_fopen) "fopen" 9 (Fn.fopen.instrs_b9 place_fopen) := by
  file_stack_block [40] ends file_neutral_edge 4

private theorem b10 : FileBlockCertificate (Fn.fopen.ir place_fopen) "fopen" 10 (Fn.fopen.instrs_b10 place_fopen) := by
  file_stack_block [40, 40, 40] ends file_call_edge 4 Fn.fopen.t_b10 place_fopen slots 59

private theorem b11 : FileBlockCertificate (Fn.fopen.ir place_fopen) "fopen" 11 (Fn.fopen.instrs_b11 place_fopen) := by
  file_stack_block [40, 40, 40] ends file_neutral_edge 4

private theorem b12 : FileBlockCertificate (Fn.fopen.ir place_fopen) "fopen" 12 (Fn.fopen.instrs_b12 place_fopen) := by
  file_stack_block [40, 32, 32, 24, 16, 8, 0] ends file_return_edge 69 Fn.fopen.t_b12 place_fopen slots 72

private theorem b13 : FileBlockCertificate (Fn.fopen.ir place_fopen) "fopen" 13 (Fn.fopen.instrs_b13 place_fopen) := by
  file_stack_block [40] ends file_call_edge 4 Fn.fopen.t_b13 place_fopen slots 55

private theorem b14 : FileBlockCertificate (Fn.fopen.ir place_fopen) "fopen" 14 (Fn.fopen.instrs_b14 place_fopen) := by
  file_stack_block [40] ends file_neutral_edge 4

private theorem b15 : FileBlockCertificate (Fn.fopen.ir place_fopen) "fopen" 15 (Fn.fopen.instrs_b15 place_fopen) := by
  file_stack_block [40, 40] ends file_neutral_edge 4

private theorem b16 : FileBlockCertificate (Fn.fopen.ir place_fopen) "fopen" 16 (Fn.fopen.instrs_b16 place_fopen) := by
  file_stack_block [40, 40] ends file_neutral_edge 4

private theorem b17 : FileBlockCertificate (Fn.fopen.ir place_fopen) "fopen" 17 (Fn.fopen.instrs_b17 place_fopen) := by
  file_stack_block [40] ends file_neutral_edge 4

private theorem b18 : FileBlockCertificate (Fn.fopen.ir place_fopen) "fopen" 18 (Fn.fopen.instrs_b18 place_fopen) := by
  file_stack_block [40] ends file_neutral_edge 4

/-- All generated blocks of `fopen`, in the order used by its image certificate. -/
theorem checked : FileSequence (Fn.fopen.ir place_fopen) "fopen" 0 Fn.fopen.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.nil)))))))))))))))))))

end ProvableZdr.Llama2c.Certificates.FileReader.Tables.Fopen
