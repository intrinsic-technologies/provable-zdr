import ProvableZdr.Mallocng.ScratchDepth.Interior.Sequence
import ProvableZdr.Llama2c.Img.Fn.__munmap.Instrs

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Munmap
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__munmap" 0 (Fn.__munmap.instrs_b0 place___munmap) := by
  stack_block [0, 8, 8, 16, 16, 24] ends call_edge 63 Fn.__munmap.t_b0 place___munmap using Img.code

private theorem b1 : BlockCertificate "__munmap" 1 (Fn.__munmap.instrs_b1 place___munmap) := by
  stack_block [24, 24, 24] ends neutral_edge 4

private theorem b2 : BlockCertificate "__munmap" 2 (Fn.__munmap.instrs_b2 place___munmap) := by
  stack_block [24] ends neutral_edge 4

private theorem b3 : BlockCertificate "__munmap" 3 (Fn.__munmap.instrs_b3 place___munmap) := by
  stack_block [24, 24] ends call_edge 4 Fn.__munmap.t_b3 place___munmap using Img.code

private theorem b4 : BlockCertificate "__munmap" 4 (Fn.__munmap.instrs_b4 place___munmap) := by
  stack_block [24, 16, 8, 0] ends return_edge 61 Fn.__munmap.t_b4 place___munmap slots 64 65

/-- All generated blocks of `__munmap`, in the order used by its image certificate. -/
theorem checked : Sequence "__munmap" 0 Fn.__munmap.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.nil)))))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Munmap
