import ProvableZdr.Mallocng.ScratchDepth.Interior.Sequence
import ProvableZdr.Llama2c.Img.Fn.__lock.Instrs

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Lock
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__lock" 0 (Fn.__lock.instrs_b0 place___lock) := by
  stack_block [0, 0, 0] ends neutral_edge 4

private theorem b1 : BlockCertificate "__lock" 1 (Fn.__lock.instrs_b1 place___lock) := by
  stack_block [0, 0, 0, 0, 0, 0] ends neutral_edge 4

private theorem b2 : BlockCertificate "__lock" 2 (Fn.__lock.instrs_b2 place___lock) := by
  stack_block [0, 0, 0] ends neutral_edge 4

private theorem b3 : BlockCertificate "__lock" 3 (Fn.__lock.instrs_b3 place___lock) := by
  stack_block [0] ends return_edge 4 Fn.__lock.t_b3 place___lock slots 56 57

private theorem b4 : BlockCertificate "__lock" 4 (Fn.__lock.instrs_b4 place___lock) := by
  stack_block [0, 0] ends neutral_edge 4

private theorem b5 : BlockCertificate "__lock" 5 (Fn.__lock.instrs_b5 place___lock) := by
  stack_block [0, 0] ends neutral_edge 4

private theorem b6 : BlockCertificate "__lock" 6 (Fn.__lock.instrs_b6 place___lock) := by
  stack_block [0, 0, 0, 0, 0] ends neutral_edge 4

private theorem b7 : BlockCertificate "__lock" 7 (Fn.__lock.instrs_b7 place___lock) := by
  stack_block [0, 0] ends neutral_edge 4

private theorem b8 : BlockCertificate "__lock" 8 (Fn.__lock.instrs_b8 place___lock) := by
  stack_block [0, 0] ends neutral_edge 4

private theorem b9 : BlockCertificate "__lock" 9 (Fn.__lock.instrs_b9 place___lock) := by
  stack_block [0, 0, 0] ends neutral_edge 4

private theorem b10 : BlockCertificate "__lock" 10 (Fn.__lock.instrs_b10 place___lock) := by
  stack_block [0, 0, 0, 0, 0] ends neutral_edge 4

private theorem b11 : BlockCertificate "__lock" 11 (Fn.__lock.instrs_b11 place___lock) := by
  stack_block [0] ends neutral_edge 4

private theorem b12 : BlockCertificate "__lock" 12 (Fn.__lock.instrs_b12 place___lock) := by
  stack_block [0, 0, 0, 0, 0, 0] ends neutral_edge 4

private theorem b13 : BlockCertificate "__lock" 13 (Fn.__lock.instrs_b13 place___lock) := by
  stack_block [0, 0, 0] ends neutral_edge 4

private theorem b14 : BlockCertificate "__lock" 14 (Fn.__lock.instrs_b14 place___lock) := by
  stack_block [0, 0, 0, 0] ends neutral_edge 4

private theorem b15 : BlockCertificate "__lock" 15 (Fn.__lock.instrs_b15 place___lock) := by
  stack_block [0] ends neutral_edge 4

private theorem b16 : BlockCertificate "__lock" 16 (Fn.__lock.instrs_b16 place___lock) := by
  stack_block [0, 0] ends neutral_edge 4

private theorem b17 : BlockCertificate "__lock" 17 (Fn.__lock.instrs_b17 place___lock) := by
  stack_block [0, 0] ends neutral_edge 4

private theorem b18 : BlockCertificate "__lock" 18 (Fn.__lock.instrs_b18 place___lock) := by
  stack_block [0] ends neutral_edge 4

private theorem b19 : BlockCertificate "__lock" 19 (Fn.__lock.instrs_b19 place___lock) := by
  stack_block [0] ends neutral_edge 4

/-- All generated blocks of `__lock`, in the order used by its image certificate. -/
theorem checked : Sequence "__lock" 0 Fn.__lock.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.cons b19 (.nil))))))))))))))))))))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Lock
