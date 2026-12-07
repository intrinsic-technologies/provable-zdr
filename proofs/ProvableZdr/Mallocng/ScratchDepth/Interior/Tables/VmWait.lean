import ProvableZdr.Mallocng.ScratchDepth.Interior.Sequence
import ProvableZdr.Llama2c.Img.Fn.__vm_wait.Instrs

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.VmWait
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__vm_wait" 0 (Fn.__vm_wait.instrs_b0 place___vm_wait) := by
  stack_block [0] ends return_edge 4 Fn.__vm_wait.t_b0 place___vm_wait slots 56 57

/-- All generated blocks of `__vm_wait`, in the order used by its image certificate. -/
theorem checked : Sequence "__vm_wait" 0 Fn.__vm_wait.instrs_from0 :=
  .cons b0 (.nil)

end ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.VmWait
