import ProvableZdr.Mallocng.ScratchDepth.Interior.Sequence
import ProvableZdr.Llama2c.Img.Fn.malloc.Instrs

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Malloc
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "malloc" 0 (Fn.malloc.instrs_b0 place_malloc) := by
  stack_block [0] ends neutral_edge 4

/-- All generated blocks of `malloc`, in the order used by its image certificate. -/
theorem checked : Sequence "malloc" 0 Fn.malloc.instrs_from0 :=
  .cons b0 (.nil)

end ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Malloc
