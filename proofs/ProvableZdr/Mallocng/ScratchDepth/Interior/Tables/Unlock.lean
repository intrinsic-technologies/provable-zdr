import ProvableZdr.Mallocng.ScratchDepth.Interior.Sequence
import ProvableZdr.Llama2c.Img.Fn.__unlock.Instrs

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Unlock
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__unlock" 0 (Fn.__unlock.instrs_b0 place___unlock) := by
  stack_block [0, 0, 0] ends neutral_edge 4

private theorem b1 : BlockCertificate "__unlock" 1 (Fn.__unlock.instrs_b1 place___unlock) := by
  stack_block [0] ends return_edge 4 Fn.__unlock.t_b1 place___unlock slots 56 57

private theorem b2 : BlockCertificate "__unlock" 2 (Fn.__unlock.instrs_b2 place___unlock) := by
  stack_block [0, 0, 0, 0] ends neutral_edge 4

private theorem b3 : BlockCertificate "__unlock" 3 (Fn.__unlock.instrs_b3 place___unlock) := by
  stack_block [0, 0, 0, 0] ends neutral_edge 4

private theorem b4 : BlockCertificate "__unlock" 4 (Fn.__unlock.instrs_b4 place___unlock) := by
  stack_block [0] ends neutral_edge 4

private theorem b5 : BlockCertificate "__unlock" 5 (Fn.__unlock.instrs_b5 place___unlock) := by
  stack_block [0, 0] ends neutral_edge 4

private theorem b6 : BlockCertificate "__unlock" 6 (Fn.__unlock.instrs_b6 place___unlock) := by
  stack_block [0, 0] ends neutral_edge 4

private theorem b7 : BlockCertificate "__unlock" 7 (Fn.__unlock.instrs_b7 place___unlock) := by
  stack_block [0] ends neutral_edge 4

private theorem b8 : BlockCertificate "__unlock" 8 (Fn.__unlock.instrs_b8 place___unlock) := by
  stack_block [0] ends return_edge 4 Fn.__unlock.t_b8 place___unlock slots 56 57

/-- All generated blocks of `__unlock`, in the order used by its image certificate. -/
theorem checked : Sequence "__unlock" 0 Fn.__unlock.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.nil)))))))))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Unlock
