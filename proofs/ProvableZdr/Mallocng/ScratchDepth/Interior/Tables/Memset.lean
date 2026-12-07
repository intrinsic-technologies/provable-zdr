import ProvableZdr.Mallocng.ScratchDepth.Interior.Sequence
import ProvableZdr.Llama2c.Img.Fn.memset.Instrs

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Memset
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "memset" 0 (Fn.memset.instrs_b0 place_memset) := by
  stack_block [0, 0, 0, 0, 0] ends neutral_edge 4

private theorem b1 : BlockCertificate "memset" 1 (Fn.memset.instrs_b1 place_memset) := by
  stack_block [0, 0] ends neutral_edge 4

private theorem b2 : BlockCertificate "memset" 2 (Fn.memset.instrs_b2 place_memset) := by
  stack_block [0, 0, 0, 0] ends neutral_edge 4

private theorem b3 : BlockCertificate "memset" 3 (Fn.memset.instrs_b3 place_memset) := by
  stack_block [0, 0, 0, 0] ends neutral_edge 4

private theorem b4 : BlockCertificate "memset" 4 (Fn.memset.instrs_b4 place_memset) := by
  stack_block [0, 0, 0, 0] ends neutral_edge 4

private theorem b5 : BlockCertificate "memset" 5 (Fn.memset.instrs_b5 place_memset) := by
  stack_block [0, 0, 0, 0] ends neutral_edge 4

private theorem b6 : BlockCertificate "memset" 6 (Fn.memset.instrs_b6 place_memset) := by
  stack_block [0, 0, 0, 0, 0, 0] ends neutral_edge 4

private theorem b7 : BlockCertificate "memset" 7 (Fn.memset.instrs_b7 place_memset) := by
  stack_block [0, 0, 0, 0, 0, 0, 0, 0] ends neutral_edge 4

private theorem b8 : BlockCertificate "memset" 8 (Fn.memset.instrs_b8 place_memset) := by
  stack_block [0, 0] ends return_edge 4 Fn.memset.t_b8 place_memset slots 58 59

private theorem b9 : BlockCertificate "memset" 9 (Fn.memset.instrs_b9 place_memset) := by
  stack_block [0, 0, 0, 0, 0] ends neutral_edge 4

private theorem b10 : BlockCertificate "memset" 10 (Fn.memset.instrs_b10 place_memset) := by
  stack_block [0] ends neutral_edge 4

private theorem b11 : BlockCertificate "memset" 11 (Fn.memset.instrs_b11 place_memset) := by
  stack_block [0] ends neutral_edge 4

private theorem b12 : BlockCertificate "memset" 12 (Fn.memset.instrs_b12 place_memset) := by
  stack_block [0, 0] ends return_edge 4 Fn.memset.t_b12 place_memset slots 58 59

private theorem b13 : BlockCertificate "memset" 13 (Fn.memset.instrs_b13 place_memset) := by
  stack_block [0, 0, 0, 0, 0, 0, 0, 0] ends neutral_edge 4

/-- All generated blocks of `memset`, in the order used by its image certificate. -/
theorem checked : Sequence "memset" 0 Fn.memset.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.nil))))))))))))))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Memset
