import ProvableZdr.Llama2c.Certificates.FileReader.Block
import ProvableZdr.Llama2c.Img.Fn.fread.Instrs

namespace ProvableZdr.Llama2c.Certificates.FileReader.Tables.Fread
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.FileReader.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : FileBlockCertificate (Fn.fread.ir place_fread) "fread" 0 (Fn.fread.instrs_b0 place_fread) := by
  file_stack_block [0, 8, 8, 8, 16, 16, 16, 24, 24, 32] ends file_neutral_edge 71

private theorem b1 : FileBlockCertificate (Fn.fread.ir place_fread) "fread" 1 (Fn.fread.instrs_b1 place_fread) := by
  file_stack_block [32, 40, 40, 48, 72, 72, 72, 72, 72, 72] ends file_neutral_edge 61

private theorem b2 : FileBlockCertificate (Fn.fread.ir place_fread) "fread" 2 (Fn.fread.instrs_b2 place_fread) := by
  file_stack_block [72, 72, 72, 72, 72, 72, 72, 72, 72] ends file_neutral_edge 4

private theorem b3 : FileBlockCertificate (Fn.fread.ir place_fread) "fread" 3 (Fn.fread.instrs_b3 place_fread) := by
  file_stack_block [72, 72, 72, 72, 72, 72] ends file_call_edge 4 Fn.fread.t_b3 place_fread slots 65

private theorem b4 : FileBlockCertificate (Fn.fread.ir place_fread) "fread" 4 (Fn.fread.instrs_b4 place_fread) := by
  file_stack_block [72, 72, 72, 72, 72] ends file_neutral_edge 4

private theorem b5 : FileBlockCertificate (Fn.fread.ir place_fread) "fread" 5 (Fn.fread.instrs_b5 place_fread) := by
  file_stack_block [72, 72] ends file_call_edge 4 Fn.fread.t_b5 place_fread slots 57

private theorem b6 : FileBlockCertificate (Fn.fread.ir place_fread) "fread" 6 (Fn.fread.instrs_b6 place_fread) := by
  file_stack_block [72, 72] ends file_neutral_edge 4

private theorem b7 : FileBlockCertificate (Fn.fread.ir place_fread) "fread" 7 (Fn.fread.instrs_b7 place_fread) := by
  file_stack_block [72, 72] ends file_call_edge 4 Fn.fread.t_b7 place_fread slots 57

private theorem b8 : FileBlockCertificate (Fn.fread.ir place_fread) "fread" 8 (Fn.fread.instrs_b8 place_fread) := by
  file_stack_block [72] ends file_neutral_edge 4

private theorem b9 : FileBlockCertificate (Fn.fread.ir place_fread) "fread" 9 (Fn.fread.instrs_b9 place_fread) := by
  file_stack_block [72, 72] ends file_neutral_edge 4

private theorem b10 : FileBlockCertificate (Fn.fread.ir place_fread) "fread" 10 (Fn.fread.instrs_b10 place_fread) := by
  file_stack_block [72, 72] ends file_neutral_edge 4

private theorem b11 : FileBlockCertificate (Fn.fread.ir place_fread) "fread" 11 (Fn.fread.instrs_b11 place_fread) := by
  file_stack_block [72, 72] ends file_call_edge 4 Fn.fread.t_b11 place_fread slots 57

private theorem b12 : FileBlockCertificate (Fn.fread.ir place_fread) "fread" 12 (Fn.fread.instrs_b12 place_fread) := by
  file_stack_block [72, 72] ends file_neutral_edge 4

private theorem b13 : FileBlockCertificate (Fn.fread.ir place_fread) "fread" 13 (Fn.fread.instrs_b13 place_fread) := by
  file_stack_block [72, 72, 72, 72] ends file_switch_call_edge 4 Fn.fread.t_b13 place_fread slots 62

private theorem b14 : FileBlockCertificate (Fn.fread.ir place_fread) "fread" 14 (Fn.fread.instrs_b14 place_fread) := by
  file_stack_block [72, 72] ends file_neutral_edge 4

private theorem b15 : FileBlockCertificate (Fn.fread.ir place_fread) "fread" 15 (Fn.fread.instrs_b15 place_fread) := by
  file_stack_block [72, 72, 72] ends file_neutral_edge 4

private theorem b16 : FileBlockCertificate (Fn.fread.ir place_fread) "fread" 16 (Fn.fread.instrs_b16 place_fread) := by
  file_stack_block [72, 72, 72, 72] ends file_neutral_edge 4

private theorem b17 : FileBlockCertificate (Fn.fread.ir place_fread) "fread" 17 (Fn.fread.instrs_b17 place_fread) := by
  file_stack_block [72, 48, 40, 32, 24, 16, 8, 0] ends file_return_edge 73 Fn.fread.t_b17 place_fread slots 76

private theorem b18 : FileBlockCertificate (Fn.fread.ir place_fread) "fread" 18 (Fn.fread.instrs_b18 place_fread) := by
  file_stack_block [72, 72, 72] ends file_neutral_edge 4

private theorem b19 : FileBlockCertificate (Fn.fread.ir place_fread) "fread" 19 (Fn.fread.instrs_b19 place_fread) := by
  file_stack_block [72, 72] ends file_neutral_edge 4

private theorem b20 : FileBlockCertificate (Fn.fread.ir place_fread) "fread" 20 (Fn.fread.instrs_b20 place_fread) := by
  file_stack_block [72, 72] ends file_call_edge 4 Fn.fread.t_b20 place_fread slots 57

private theorem b21 : FileBlockCertificate (Fn.fread.ir place_fread) "fread" 21 (Fn.fread.instrs_b21 place_fread) := by
  file_stack_block [72] ends file_neutral_edge 4

/-- All generated blocks of `fread`, in the order used by its image certificate. -/
theorem checked : FileSequence (Fn.fread.ir place_fread) "fread" 0 Fn.fread.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.cons b19 (.cons b20 (.cons b21 (.nil))))))))))))))))))))))

end ProvableZdr.Llama2c.Certificates.FileReader.Tables.Fread
