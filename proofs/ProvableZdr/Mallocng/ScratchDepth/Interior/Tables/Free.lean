import ProvableZdr.Mallocng.ScratchDepth.Interior.Sequence
import ProvableZdr.Llama2c.Img.Fn.free.Instrs

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Free
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "free" 0 (Fn.free.instrs_b0 place_free) := by
  stack_block [0] ends neutral_edge 4

/-- All generated blocks of `free`, in the order used by its image certificate. -/
theorem checked : Sequence "free" 0 Fn.free.instrs_from0 :=
  .cons b0 (.nil)

end ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Free
