import ProvableZdr.Mallocng.ScratchDepth.Interior.Sequence
import ProvableZdr.Llama2c.Img.Fn.__errno_location.Instrs

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.ErrnoLocation
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__errno_location" 0 (Fn.__errno_location.instrs_b0 place___errno_location) := by
  stack_block [0, 0, 0] ends return_edge 4 Fn.__errno_location.t_b0 place___errno_location slots 60 61

/-- All generated blocks of `__errno_location`, in the order used by its image certificate. -/
theorem checked : Sequence "__errno_location" 0 Fn.__errno_location.instrs_from0 :=
  .cons b0 (.nil)

end ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.ErrnoLocation
