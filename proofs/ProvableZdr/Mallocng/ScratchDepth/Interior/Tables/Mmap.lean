import ProvableZdr.Mallocng.ScratchDepth.Interior.Sequence
import ProvableZdr.Llama2c.Img.Fn.__mmap.Instrs

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Mmap
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__mmap" 0 (Fn.__mmap.instrs_b0 place___mmap) := by
  stack_block [0, 8, 16, 56, 56] ends neutral_edge 59

private theorem b1 : BlockCertificate "__mmap" 1 (Fn.__mmap.instrs_b1 place___mmap) := by
  stack_block [56, 56, 56] ends neutral_edge 4

private theorem b2 : BlockCertificate "__mmap" 2 (Fn.__mmap.instrs_b2 place___mmap) := by
  stack_block [56, 56, 56, 56] ends neutral_edge 4

private theorem b3 : BlockCertificate "__mmap" 3 (Fn.__mmap.instrs_b3 place___mmap) := by
  stack_block [56, 56, 56, 56, 56] ends neutral_edge 4

private theorem b4 : BlockCertificate "__mmap" 4 (Fn.__mmap.instrs_b4 place___mmap) := by
  stack_block [56] ends neutral_edge 4

private theorem b5 : BlockCertificate "__mmap" 5 (Fn.__mmap.instrs_b5 place___mmap) := by
  stack_block [56, 56, 56] ends neutral_edge 4

private theorem b6 : BlockCertificate "__mmap" 6 (Fn.__mmap.instrs_b6 place___mmap) := by
  stack_block [56, 56] ends neutral_edge 4

private theorem b7 : BlockCertificate "__mmap" 7 (Fn.__mmap.instrs_b7 place___mmap) := by
  stack_block [56, 56, 56, 56, 56] ends neutral_edge 4

private theorem b8 : BlockCertificate "__mmap" 8 (Fn.__mmap.instrs_b8 place___mmap) := by
  stack_block [56, 16, 8, 0] ends neutral_edge 61

private theorem b9 : BlockCertificate "__mmap" 9 (Fn.__mmap.instrs_b9 place___mmap) := by
  stack_block [56] ends call_edge 4 Fn.__mmap.t_b9 place___mmap using Img.code

private theorem b10 : BlockCertificate "__mmap" 10 (Fn.__mmap.instrs_b10 place___mmap) := by
  stack_block [56] ends neutral_edge 4

private theorem b11 : BlockCertificate "__mmap" 11 (Fn.__mmap.instrs_b11 place___mmap) := by
  stack_block [56, 16, 16, 8, 0] ends return_edge 63 Fn.__mmap.t_b11 place___mmap slots 66 67

private theorem b12 : BlockCertificate "__mmap" 12 (Fn.__mmap.instrs_b12 place___mmap) := by
  stack_block [56] ends call_edge 4 Fn.__mmap.t_b12 place___mmap using Img.code

private theorem b13 : BlockCertificate "__mmap" 13 (Fn.__mmap.instrs_b13 place___mmap) := by
  stack_block [56, 56] ends neutral_edge 4

private theorem b14 : BlockCertificate "__mmap" 14 (Fn.__mmap.instrs_b14 place___mmap) := by
  stack_block [56, 56, 56, 56, 56] ends call_edge 4 Fn.__mmap.t_b14 place___mmap using Img.code

private theorem b15 : BlockCertificate "__mmap" 15 (Fn.__mmap.instrs_b15 place___mmap) := by
  stack_block [56, 56, 56, 56, 56] ends neutral_edge 4

/-- All generated blocks of `__mmap`, in the order used by its image certificate. -/
theorem checked : Sequence "__mmap" 0 Fn.__mmap.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.nil))))))))))))))))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Mmap
