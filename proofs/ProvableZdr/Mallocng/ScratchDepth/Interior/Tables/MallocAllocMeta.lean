import ProvableZdr.Mallocng.ScratchDepth.Interior.Sequence
import ProvableZdr.Llama2c.Img.Fn.__malloc_alloc_meta.Instrs

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.MallocAllocMeta
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__malloc_alloc_meta" 0 (Fn.__malloc_alloc_meta.instrs_b0 place___malloc_alloc_meta) := by
  stack_block [0, 8, 16, 24, 40, 40, 40] ends neutral_edge 61

private theorem b1 : BlockCertificate "__malloc_alloc_meta" 1 (Fn.__malloc_alloc_meta.instrs_b1 place___malloc_alloc_meta) := by
  stack_block [40, 40, 40] ends neutral_edge 4

private theorem b2 : BlockCertificate "__malloc_alloc_meta" 2 (Fn.__malloc_alloc_meta.instrs_b2 place___malloc_alloc_meta) := by
  stack_block [40, 40, 40] ends neutral_edge 4

private theorem b3 : BlockCertificate "__malloc_alloc_meta" 3 (Fn.__malloc_alloc_meta.instrs_b3 place___malloc_alloc_meta) := by
  stack_block [40, 40, 40, 40, 40, 40] ends neutral_edge 4

private theorem b4 : BlockCertificate "__malloc_alloc_meta" 4 (Fn.__malloc_alloc_meta.instrs_b4 place___malloc_alloc_meta) := by
  stack_block [40, 40] ends neutral_edge 4

private theorem b5 : BlockCertificate "__malloc_alloc_meta" 5 (Fn.__malloc_alloc_meta.instrs_b5 place___malloc_alloc_meta) := by
  stack_block [40, 24, 24, 16, 8, 0] ends return_edge 66 Fn.__malloc_alloc_meta.t_b5 place___malloc_alloc_meta slots 69 70

private theorem b6 : BlockCertificate "__malloc_alloc_meta" 6 (Fn.__malloc_alloc_meta.instrs_b6 place___malloc_alloc_meta) := by
  stack_block [40, 40, 40, 40, 40, 40] ends neutral_edge 4

private theorem b7 : BlockCertificate "__malloc_alloc_meta" 7 (Fn.__malloc_alloc_meta.instrs_b7 place___malloc_alloc_meta) := by
  stack_block [40] ends neutral_edge 4

private theorem b8 : BlockCertificate "__malloc_alloc_meta" 8 (Fn.__malloc_alloc_meta.instrs_b8 place___malloc_alloc_meta) := by
  stack_block [40, 40, 40] ends neutral_edge 4

private theorem b9 : BlockCertificate "__malloc_alloc_meta" 9 (Fn.__malloc_alloc_meta.instrs_b9 place___malloc_alloc_meta) := by
  stack_block [40, 40] ends neutral_edge 4

private theorem b10 : BlockCertificate "__malloc_alloc_meta" 10 (Fn.__malloc_alloc_meta.instrs_b10 place___malloc_alloc_meta) := by
  stack_block [40, 40, 40, 40, 40] ends call_edge 4 Fn.__malloc_alloc_meta.t_b10 place___malloc_alloc_meta using Img.code

private theorem b11 : BlockCertificate "__malloc_alloc_meta" 11 (Fn.__malloc_alloc_meta.instrs_b11 place___malloc_alloc_meta) := by
  stack_block [40, 40] ends neutral_edge 4

private theorem b12 : BlockCertificate "__malloc_alloc_meta" 12 (Fn.__malloc_alloc_meta.instrs_b12 place___malloc_alloc_meta) := by
  stack_block [40, 40, 40, 40] ends neutral_edge 4

private theorem b13 : BlockCertificate "__malloc_alloc_meta" 13 (Fn.__malloc_alloc_meta.instrs_b13 place___malloc_alloc_meta) := by
  stack_block [40, 40, 40] ends neutral_edge 4

private theorem b14 : BlockCertificate "__malloc_alloc_meta" 14 (Fn.__malloc_alloc_meta.instrs_b14 place___malloc_alloc_meta) := by
  stack_block [40, 40] ends neutral_edge 4

private theorem b15 : BlockCertificate "__malloc_alloc_meta" 15 (Fn.__malloc_alloc_meta.instrs_b15 place___malloc_alloc_meta) := by
  stack_block [40, 40, 40, 40, 40, 40] ends neutral_edge 4

private theorem b16 : BlockCertificate "__malloc_alloc_meta" 16 (Fn.__malloc_alloc_meta.instrs_b16 place___malloc_alloc_meta) := by
  stack_block [40, 40, 40] ends neutral_edge 4

private theorem b17 : BlockCertificate "__malloc_alloc_meta" 17 (Fn.__malloc_alloc_meta.instrs_b17 place___malloc_alloc_meta) := by
  stack_block [40, 40, 40, 40] ends neutral_edge 4

private theorem b18 : BlockCertificate "__malloc_alloc_meta" 18 (Fn.__malloc_alloc_meta.instrs_b18 place___malloc_alloc_meta) := by
  stack_block [40, 40, 40, 40] ends call_edge 4 Fn.__malloc_alloc_meta.t_b18 place___malloc_alloc_meta using Img.code

private theorem b19 : BlockCertificate "__malloc_alloc_meta" 19 (Fn.__malloc_alloc_meta.instrs_b19 place___malloc_alloc_meta) := by
  stack_block [40, 40] ends neutral_edge 4

private theorem b20 : BlockCertificate "__malloc_alloc_meta" 20 (Fn.__malloc_alloc_meta.instrs_b20 place___malloc_alloc_meta) := by
  stack_block [40, 40, 40] ends neutral_edge 4

private theorem b21 : BlockCertificate "__malloc_alloc_meta" 21 (Fn.__malloc_alloc_meta.instrs_b21 place___malloc_alloc_meta) := by
  stack_block [40, 40, 40] ends neutral_edge 4

private theorem b22 : BlockCertificate "__malloc_alloc_meta" 22 (Fn.__malloc_alloc_meta.instrs_b22 place___malloc_alloc_meta) := by
  stack_block [40, 40] ends neutral_edge 4

private theorem b23 : BlockCertificate "__malloc_alloc_meta" 23 (Fn.__malloc_alloc_meta.instrs_b23 place___malloc_alloc_meta) := by
  stack_block [40, 40] ends neutral_edge 4

private theorem b24 : BlockCertificate "__malloc_alloc_meta" 24 (Fn.__malloc_alloc_meta.instrs_b24 place___malloc_alloc_meta) := by
  stack_block [40] ends neutral_edge 4

private theorem b25 : BlockCertificate "__malloc_alloc_meta" 25 (Fn.__malloc_alloc_meta.instrs_b25 place___malloc_alloc_meta) := by
  stack_block [40, 40, 40] ends neutral_edge 4

private theorem b26 : BlockCertificate "__malloc_alloc_meta" 26 (Fn.__malloc_alloc_meta.instrs_b26 place___malloc_alloc_meta) := by
  stack_block [40, 40, 40, 40] ends neutral_edge 4

private theorem b27 : BlockCertificate "__malloc_alloc_meta" 27 (Fn.__malloc_alloc_meta.instrs_b27 place___malloc_alloc_meta) := by
  stack_block [40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40] ends call_edge 4 Fn.__malloc_alloc_meta.t_b27 place___malloc_alloc_meta using Img.code

private theorem b28 : BlockCertificate "__malloc_alloc_meta" 28 (Fn.__malloc_alloc_meta.instrs_b28 place___malloc_alloc_meta) := by
  stack_block [40, 40] ends neutral_edge 4

private theorem b29 : BlockCertificate "__malloc_alloc_meta" 29 (Fn.__malloc_alloc_meta.instrs_b29 place___malloc_alloc_meta) := by
  stack_block [40, 40, 40, 40, 40, 40, 40] ends neutral_edge 4

private theorem b30 : BlockCertificate "__malloc_alloc_meta" 30 (Fn.__malloc_alloc_meta.instrs_b30 place___malloc_alloc_meta) := by
  stack_block [40] ends neutral_edge 4

private theorem b31 : BlockCertificate "__malloc_alloc_meta" 31 (Fn.__malloc_alloc_meta.instrs_b31 place___malloc_alloc_meta) := by
  stack_block [40, 40, 40, 40, 40, 40] ends neutral_edge 4

private theorem b32 : BlockCertificate "__malloc_alloc_meta" 32 (Fn.__malloc_alloc_meta.instrs_b32 place___malloc_alloc_meta) := by
  stack_block [40] ends neutral_edge 4

private theorem b33 : BlockCertificate "__malloc_alloc_meta" 33 (Fn.__malloc_alloc_meta.instrs_b33 place___malloc_alloc_meta) := by
  stack_block [40, 40, 40, 40, 40, 40, 40, 40, 40] ends neutral_edge 4

private theorem b34 : BlockCertificate "__malloc_alloc_meta" 34 (Fn.__malloc_alloc_meta.instrs_b34 place___malloc_alloc_meta) := by
  stack_block [40, 40, 40] ends neutral_edge 4

private theorem b35 : BlockCertificate "__malloc_alloc_meta" 35 (Fn.__malloc_alloc_meta.instrs_b35 place___malloc_alloc_meta) := by
  stack_block [40] ends neutral_edge 4

private theorem b36 : BlockCertificate "__malloc_alloc_meta" 36 (Fn.__malloc_alloc_meta.instrs_b36 place___malloc_alloc_meta) := by
  stack_block [40, 40, 40, 40, 40, 40, 40, 40] ends neutral_edge 4

private theorem b37 : BlockCertificate "__malloc_alloc_meta" 37 (Fn.__malloc_alloc_meta.instrs_b37 place___malloc_alloc_meta) := by
  stack_block [40] ends neutral_edge 4

private theorem b38 : BlockCertificate "__malloc_alloc_meta" 38 (Fn.__malloc_alloc_meta.instrs_b38 place___malloc_alloc_meta) := by
  stack_block [40, 40] ends neutral_edge 4

private theorem b39 : BlockCertificate "__malloc_alloc_meta" 39 (Fn.__malloc_alloc_meta.instrs_b39 place___malloc_alloc_meta) := by
  stack_block [40, 40, 40, 40, 40, 40, 40] ends call_edge 4 Fn.__malloc_alloc_meta.t_b39 place___malloc_alloc_meta using Img.code

private theorem b40 : BlockCertificate "__malloc_alloc_meta" 40 (Fn.__malloc_alloc_meta.instrs_b40 place___malloc_alloc_meta) := by
  stack_block [40, 40, 40] ends neutral_edge 4

private theorem b41 : BlockCertificate "__malloc_alloc_meta" 41 (Fn.__malloc_alloc_meta.instrs_b41 place___malloc_alloc_meta) := by
  stack_block [40] ends call_edge 4 Fn.__malloc_alloc_meta.t_b41 place___malloc_alloc_meta using Img.code

private theorem b42 : BlockCertificate "__malloc_alloc_meta" 42 (Fn.__malloc_alloc_meta.instrs_b42 place___malloc_alloc_meta) := by
  stack_block [40, 40] ends neutral_edge 4

private theorem b43 : BlockCertificate "__malloc_alloc_meta" 43 (Fn.__malloc_alloc_meta.instrs_b43 place___malloc_alloc_meta) := by
  stack_block [40] ends neutral_edge 4

private theorem b44 : BlockCertificate "__malloc_alloc_meta" 44 (Fn.__malloc_alloc_meta.instrs_b44 place___malloc_alloc_meta) := by
  stack_block [40, 40] ends neutral_edge 4

private theorem b45 : BlockCertificate "__malloc_alloc_meta" 45 (Fn.__malloc_alloc_meta.instrs_b45 place___malloc_alloc_meta) := by
  stack_block [40, 40, 40] ends neutral_edge 4

private theorem b46 : BlockCertificate "__malloc_alloc_meta" 46 (Fn.__malloc_alloc_meta.instrs_b46 place___malloc_alloc_meta) := by
  stack_block [40, 40] ends neutral_edge 4

/-- All generated blocks of `__malloc_alloc_meta`, in the order used by its image certificate. -/
theorem checked : Sequence "__malloc_alloc_meta" 0 Fn.__malloc_alloc_meta.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.cons b19 (.cons b20 (.cons b21 (.cons b22 (.cons b23 (.cons b24 (.cons b25 (.cons b26 (.cons b27 (.cons b28 (.cons b29 (.cons b30 (.cons b31 (.cons b32 (.cons b33 (.cons b34 (.cons b35 (.cons b36 (.cons b37 (.cons b38 (.cons b39 (.cons b40 (.cons b41 (.cons b42 (.cons b43 (.cons b44 (.cons b45 (.cons b46 (.nil)))))))))))))))))))))))))))))))))))))))))))))))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.MallocAllocMeta
