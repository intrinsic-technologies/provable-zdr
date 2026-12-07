import ProvableZdr.Llama2c.Certificates.FileReader.Block
import ProvableZdr.Llama2c.Img.Fn.__strchrnul.Instrs

namespace ProvableZdr.Llama2c.Certificates.FileReader.Tables.Strchrnul
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.FileReader.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : FileBlockCertificate (Fn.__strchrnul.ir place___strchrnul) "__strchrnul" 0 (Fn.__strchrnul.instrs_b0 place___strchrnul) := by
  file_stack_block [0, 0, 8, 8, 8] ends file_neutral_edge 57

private theorem b1 : FileBlockCertificate (Fn.__strchrnul.ir place___strchrnul) "__strchrnul" 1 (Fn.__strchrnul.instrs_b1 place___strchrnul) := by
  file_stack_block [8, 8] ends file_neutral_edge 4

private theorem b2 : FileBlockCertificate (Fn.__strchrnul.ir place___strchrnul) "__strchrnul" 2 (Fn.__strchrnul.instrs_b2 place___strchrnul) := by
  file_stack_block [8, 8, 8] ends file_neutral_edge 4

private theorem b3 : FileBlockCertificate (Fn.__strchrnul.ir place___strchrnul) "__strchrnul" 3 (Fn.__strchrnul.instrs_b3 place___strchrnul) := by
  file_stack_block [8, 8] ends file_neutral_edge 4

private theorem b4 : FileBlockCertificate (Fn.__strchrnul.ir place___strchrnul) "__strchrnul" 4 (Fn.__strchrnul.instrs_b4 place___strchrnul) := by
  file_stack_block [8, 8] ends file_neutral_edge 4

private theorem b5 : FileBlockCertificate (Fn.__strchrnul.ir place___strchrnul) "__strchrnul" 5 (Fn.__strchrnul.instrs_b5 place___strchrnul) := by
  file_stack_block [8] ends file_call_edge 4 Fn.__strchrnul.t_b5 place___strchrnul slots 55

private theorem b6 : FileBlockCertificate (Fn.__strchrnul.ir place___strchrnul) "__strchrnul" 6 (Fn.__strchrnul.instrs_b6 place___strchrnul) := by
  file_stack_block [8] ends file_neutral_edge 4

private theorem b7 : FileBlockCertificate (Fn.__strchrnul.ir place___strchrnul) "__strchrnul" 7 (Fn.__strchrnul.instrs_b7 place___strchrnul) := by
  file_stack_block [8, 8, 0] ends file_return_edge 58 Fn.__strchrnul.t_b7 place___strchrnul slots 61

private theorem b8 : FileBlockCertificate (Fn.__strchrnul.ir place___strchrnul) "__strchrnul" 8 (Fn.__strchrnul.instrs_b8 place___strchrnul) := by
  file_stack_block [8, 8, 8, 8, 8, 8, 8, 8, 8] ends file_neutral_edge 4

private theorem b9 : FileBlockCertificate (Fn.__strchrnul.ir place___strchrnul) "__strchrnul" 9 (Fn.__strchrnul.instrs_b9 place___strchrnul) := by
  file_stack_block [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] ends file_neutral_edge 4

private theorem b10 : FileBlockCertificate (Fn.__strchrnul.ir place___strchrnul) "__strchrnul" 10 (Fn.__strchrnul.instrs_b10 place___strchrnul) := by
  file_stack_block [8, 8] ends file_neutral_edge 4

private theorem b11 : FileBlockCertificate (Fn.__strchrnul.ir place___strchrnul) "__strchrnul" 11 (Fn.__strchrnul.instrs_b11 place___strchrnul) := by
  file_stack_block [8] ends file_neutral_edge 4

private theorem b12 : FileBlockCertificate (Fn.__strchrnul.ir place___strchrnul) "__strchrnul" 12 (Fn.__strchrnul.instrs_b12 place___strchrnul) := by
  file_stack_block [8, 8, 8] ends file_neutral_edge 4

private theorem b13 : FileBlockCertificate (Fn.__strchrnul.ir place___strchrnul) "__strchrnul" 13 (Fn.__strchrnul.instrs_b13 place___strchrnul) := by
  file_stack_block [8, 8] ends file_neutral_edge 4

private theorem b14 : FileBlockCertificate (Fn.__strchrnul.ir place___strchrnul) "__strchrnul" 14 (Fn.__strchrnul.instrs_b14 place___strchrnul) := by
  file_stack_block [8] ends file_neutral_edge 4

/-- All generated blocks of `__strchrnul`, in the order used by its image certificate. -/
theorem checked : FileSequence (Fn.__strchrnul.ir place___strchrnul) "__strchrnul" 0 Fn.__strchrnul.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.nil)))))))))))))))

end ProvableZdr.Llama2c.Certificates.FileReader.Tables.Strchrnul
