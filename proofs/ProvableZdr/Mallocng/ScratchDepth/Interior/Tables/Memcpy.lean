import ProvableZdr.Mallocng.ScratchDepth.Interior.Sequence
import ProvableZdr.Llama2c.Img.Fn.memcpy.Instrs

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Memcpy
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "memcpy" 0 (Fn.memcpy.instrs_b0 place_memcpy) := by
  stack_block [0, 0, 0] ends neutral_edge 4

private theorem b1 : BlockCertificate "memcpy" 1 (Fn.memcpy.instrs_b1 place_memcpy) := by
  stack_block [0, 0] ends neutral_edge 4

private theorem b2 : BlockCertificate "memcpy" 2 (Fn.memcpy.instrs_b2 place_memcpy) := by
  stack_block [0, 0, 0, 0] ends neutral_edge 4

private theorem b3 : BlockCertificate "memcpy" 3 (Fn.memcpy.instrs_b3 place_memcpy) := by
  stack_block [0, 0] ends neutral_edge 4

private theorem b4 : BlockCertificate "memcpy" 4 (Fn.memcpy.instrs_b4 place_memcpy) := by
  stack_block [0] ends neutral_edge 4

private theorem b5 : BlockCertificate "memcpy" 5 (Fn.memcpy.instrs_b5 place_memcpy) := by
  stack_block [0, 0] ends neutral_edge 4

private theorem b6 : BlockCertificate "memcpy" 6 (Fn.memcpy.instrs_b6 place_memcpy) := by
  stack_block [0, 0, 0] ends neutral_edge 4

private theorem b7 : BlockCertificate "memcpy" 7 (Fn.memcpy.instrs_b7 place_memcpy) := by
  stack_block [0] ends return_edge 4 Fn.memcpy.t_b7 place_memcpy slots 56 57

/-- All generated blocks of `memcpy`, in the order used by its image certificate. -/
theorem checked : Sequence "memcpy" 0 Fn.memcpy.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.nil))))))))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Memcpy
