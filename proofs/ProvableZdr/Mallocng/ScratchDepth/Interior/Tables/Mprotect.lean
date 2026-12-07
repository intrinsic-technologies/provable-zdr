import ProvableZdr.Mallocng.ScratchDepth.Interior.Sequence
import ProvableZdr.Llama2c.Img.Fn.__mprotect.Instrs

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Mprotect
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__mprotect" 0 (Fn.__mprotect.instrs_b0 place___mprotect) := by
  stack_block [0, 0, 0, 8, 8, 8, 8, 8] ends neutral_edge 59

private theorem b1 : BlockCertificate "__mprotect" 1 (Fn.__mprotect.instrs_b1 place___mprotect) := by
  stack_block [8] ends neutral_edge 4

private theorem b2 : BlockCertificate "__mprotect" 2 (Fn.__mprotect.instrs_b2 place___mprotect) := by
  stack_block [8, 8] ends call_edge 4 Fn.__mprotect.t_b2 place___mprotect using Img.code

private theorem b3 : BlockCertificate "__mprotect" 3 (Fn.__mprotect.instrs_b3 place___mprotect) := by
  stack_block [8, 0] ends return_edge 55 Fn.__mprotect.t_b3 place___mprotect slots 58 59

/-- All generated blocks of `__mprotect`, in the order used by its image certificate. -/
theorem checked : Sequence "__mprotect" 0 Fn.__mprotect.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.nil))))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Mprotect
