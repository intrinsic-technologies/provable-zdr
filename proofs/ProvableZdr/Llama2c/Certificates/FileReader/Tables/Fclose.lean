import ProvableZdr.Llama2c.Certificates.FileReader.Block
import ProvableZdr.Llama2c.Img.Fn.fclose.Instrs

namespace ProvableZdr.Llama2c.Certificates.FileReader.Tables.Fclose
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.FileReader.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : FileBlockCertificate (Fn.fclose.ir place_fclose) "fclose" 0 (Fn.fclose.instrs_b0 place_fclose) := by
  file_stack_block [0, 8, 16, 24, 24, 24, 24] ends file_neutral_edge 59

private theorem b1 : FileBlockCertificate (Fn.fclose.ir place_fclose) "fclose" 1 (Fn.fclose.instrs_b1 place_fclose) := by
  file_stack_block [24] ends file_call_edge 4 Fn.fclose.t_b1 place_fclose slots 55

private theorem b2 : FileBlockCertificate (Fn.fclose.ir place_fclose) "fclose" 2 (Fn.fclose.instrs_b2 place_fclose) := by
  file_stack_block [24, 24, 24] ends file_switch_call_edge 4 Fn.fclose.t_b2 place_fclose slots 60

private theorem b3 : FileBlockCertificate (Fn.fclose.ir place_fclose) "fclose" 3 (Fn.fclose.instrs_b3 place_fclose) := by
  file_stack_block [24] ends file_neutral_edge 4

private theorem b4 : FileBlockCertificate (Fn.fclose.ir place_fclose) "fclose" 4 (Fn.fclose.instrs_b4 place_fclose) := by
  file_stack_block [24, 24] ends file_neutral_edge 4

private theorem b5 : FileBlockCertificate (Fn.fclose.ir place_fclose) "fclose" 5 (Fn.fclose.instrs_b5 place_fclose) := by
  file_stack_block [24, 24, 16, 8, 0] ends file_return_edge 64 Fn.fclose.t_b5 place_fclose slots 67

private theorem b6 : FileBlockCertificate (Fn.fclose.ir place_fclose) "fclose" 6 (Fn.fclose.instrs_b6 place_fclose) := by
  file_stack_block [24] ends file_call_edge 4 Fn.fclose.t_b6 place_fclose slots 55

private theorem b7 : FileBlockCertificate (Fn.fclose.ir place_fclose) "fclose" 7 (Fn.fclose.instrs_b7 place_fclose) := by
  file_stack_block [24, 24, 24] ends file_call_edge 4 Fn.fclose.t_b7 place_fclose slots 59

private theorem b8 : FileBlockCertificate (Fn.fclose.ir place_fclose) "fclose" 8 (Fn.fclose.instrs_b8 place_fclose) := by
  file_stack_block [24, 24, 24] ends file_switch_call_edge 4 Fn.fclose.t_b8 place_fclose slots 60

private theorem b9 : FileBlockCertificate (Fn.fclose.ir place_fclose) "fclose" 9 (Fn.fclose.instrs_b9 place_fclose) := by
  file_stack_block [24, 24, 24] ends file_neutral_edge 4

private theorem b10 : FileBlockCertificate (Fn.fclose.ir place_fclose) "fclose" 10 (Fn.fclose.instrs_b10 place_fclose) := by
  file_stack_block [24, 24] ends file_call_edge 4 Fn.fclose.t_b10 place_fclose slots 57

private theorem b11 : FileBlockCertificate (Fn.fclose.ir place_fclose) "fclose" 11 (Fn.fclose.instrs_b11 place_fclose) := by
  file_stack_block [24] ends file_neutral_edge 4

private theorem b12 : FileBlockCertificate (Fn.fclose.ir place_fclose) "fclose" 12 (Fn.fclose.instrs_b12 place_fclose) := by
  file_stack_block [24, 24] ends file_call_edge 4 Fn.fclose.t_b12 place_fclose slots 57

private theorem b13 : FileBlockCertificate (Fn.fclose.ir place_fclose) "fclose" 13 (Fn.fclose.instrs_b13 place_fclose) := by
  file_stack_block [24] ends file_call_edge 4 Fn.fclose.t_b13 place_fclose slots 55

private theorem b14 : FileBlockCertificate (Fn.fclose.ir place_fclose) "fclose" 14 (Fn.fclose.instrs_b14 place_fclose) := by
  file_stack_block [24, 24, 24] ends file_neutral_edge 4

private theorem b15 : FileBlockCertificate (Fn.fclose.ir place_fclose) "fclose" 15 (Fn.fclose.instrs_b15 place_fclose) := by
  file_stack_block [24, 24] ends file_neutral_edge 4

private theorem b16 : FileBlockCertificate (Fn.fclose.ir place_fclose) "fclose" 16 (Fn.fclose.instrs_b16 place_fclose) := by
  file_stack_block [24, 24, 24] ends file_neutral_edge 4

private theorem b17 : FileBlockCertificate (Fn.fclose.ir place_fclose) "fclose" 17 (Fn.fclose.instrs_b17 place_fclose) := by
  file_stack_block [24, 24] ends file_neutral_edge 4

private theorem b18 : FileBlockCertificate (Fn.fclose.ir place_fclose) "fclose" 18 (Fn.fclose.instrs_b18 place_fclose) := by
  file_stack_block [24, 24] ends file_neutral_edge 4

private theorem b19 : FileBlockCertificate (Fn.fclose.ir place_fclose) "fclose" 19 (Fn.fclose.instrs_b19 place_fclose) := by
  file_stack_block [24] ends file_call_edge 4 Fn.fclose.t_b19 place_fclose slots 55

private theorem b20 : FileBlockCertificate (Fn.fclose.ir place_fclose) "fclose" 20 (Fn.fclose.instrs_b20 place_fclose) := by
  file_stack_block [24, 24] ends file_call_edge 4 Fn.fclose.t_b20 place_fclose slots 57

private theorem b21 : FileBlockCertificate (Fn.fclose.ir place_fclose) "fclose" 21 (Fn.fclose.instrs_b21 place_fclose) := by
  file_stack_block [24, 24] ends file_call_edge 4 Fn.fclose.t_b21 place_fclose slots 57

private theorem b22 : FileBlockCertificate (Fn.fclose.ir place_fclose) "fclose" 22 (Fn.fclose.instrs_b22 place_fclose) := by
  file_stack_block [24] ends file_neutral_edge 4

private theorem b23 : FileBlockCertificate (Fn.fclose.ir place_fclose) "fclose" 23 (Fn.fclose.instrs_b23 place_fclose) := by
  file_stack_block [24, 24, 24] ends file_neutral_edge 4

/-- All generated blocks of `fclose`, in the order used by its image certificate. -/
theorem checked : FileSequence (Fn.fclose.ir place_fclose) "fclose" 0 Fn.fclose.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.cons b19 (.cons b20 (.cons b21 (.cons b22 (.cons b23 (.nil))))))))))))))))))))))))

end ProvableZdr.Llama2c.Certificates.FileReader.Tables.Fclose
