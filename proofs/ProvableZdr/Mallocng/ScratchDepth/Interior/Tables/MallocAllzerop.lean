import ProvableZdr.Mallocng.ScratchDepth.Interior.Sequence
import ProvableZdr.Llama2c.Img.Fn.__malloc_allzerop.Instrs

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.MallocAllzerop
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__malloc_allzerop" 0 (Fn.__malloc_allzerop.instrs_b0 place___malloc_allzerop) := by
  stack_block [0, 0] ends neutral_edge 4

private theorem b1 : BlockCertificate "__malloc_allzerop" 1 (Fn.__malloc_allzerop.instrs_b1 place___malloc_allzerop) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__malloc_allzerop.instrs_b1 place___malloc_allzerop).map) live |>.elim

private theorem b2 : BlockCertificate "__malloc_allzerop" 2 (Fn.__malloc_allzerop.instrs_b2 place___malloc_allzerop) := by
  stack_block [0, 0, 0, 0, 0, 0, 0] ends neutral_edge 4

private theorem b3 : BlockCertificate "__malloc_allzerop" 3 (Fn.__malloc_allzerop.instrs_b3 place___malloc_allzerop) := by
  stack_block [0, 0] ends neutral_edge 4

private theorem b4 : BlockCertificate "__malloc_allzerop" 4 (Fn.__malloc_allzerop.instrs_b4 place___malloc_allzerop) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__malloc_allzerop.instrs_b4 place___malloc_allzerop).map) live |>.elim

private theorem b5 : BlockCertificate "__malloc_allzerop" 5 (Fn.__malloc_allzerop.instrs_b5 place___malloc_allzerop) := by
  stack_block [0, 0, 0] ends neutral_edge 4

private theorem b6 : BlockCertificate "__malloc_allzerop" 6 (Fn.__malloc_allzerop.instrs_b6 place___malloc_allzerop) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__malloc_allzerop.instrs_b6 place___malloc_allzerop).map) live |>.elim

private theorem b7 : BlockCertificate "__malloc_allzerop" 7 (Fn.__malloc_allzerop.instrs_b7 place___malloc_allzerop) := by
  stack_block [0, 0, 0, 0, 0, 0, 0, 0] ends neutral_edge 4

private theorem b8 : BlockCertificate "__malloc_allzerop" 8 (Fn.__malloc_allzerop.instrs_b8 place___malloc_allzerop) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__malloc_allzerop.instrs_b8 place___malloc_allzerop).map) live |>.elim

private theorem b9 : BlockCertificate "__malloc_allzerop" 9 (Fn.__malloc_allzerop.instrs_b9 place___malloc_allzerop) := by
  stack_block [0, 0, 0, 0] ends neutral_edge 4

private theorem b10 : BlockCertificate "__malloc_allzerop" 10 (Fn.__malloc_allzerop.instrs_b10 place___malloc_allzerop) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__malloc_allzerop.instrs_b10 place___malloc_allzerop).map) live |>.elim

private theorem b11 : BlockCertificate "__malloc_allzerop" 11 (Fn.__malloc_allzerop.instrs_b11 place___malloc_allzerop) := by
  stack_block [0, 0, 0] ends neutral_edge 4

private theorem b12 : BlockCertificate "__malloc_allzerop" 12 (Fn.__malloc_allzerop.instrs_b12 place___malloc_allzerop) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__malloc_allzerop.instrs_b12 place___malloc_allzerop).map) live |>.elim

private theorem b13 : BlockCertificate "__malloc_allzerop" 13 (Fn.__malloc_allzerop.instrs_b13 place___malloc_allzerop) := by
  stack_block [0, 0, 0] ends neutral_edge 4

private theorem b14 : BlockCertificate "__malloc_allzerop" 14 (Fn.__malloc_allzerop.instrs_b14 place___malloc_allzerop) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__malloc_allzerop.instrs_b14 place___malloc_allzerop).map) live |>.elim

private theorem b15 : BlockCertificate "__malloc_allzerop" 15 (Fn.__malloc_allzerop.instrs_b15 place___malloc_allzerop) := by
  stack_block [0, 0, 0, 0, 0] ends neutral_edge 4

private theorem b16 : BlockCertificate "__malloc_allzerop" 16 (Fn.__malloc_allzerop.instrs_b16 place___malloc_allzerop) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__malloc_allzerop.instrs_b16 place___malloc_allzerop).map) live |>.elim

private theorem b17 : BlockCertificate "__malloc_allzerop" 17 (Fn.__malloc_allzerop.instrs_b17 place___malloc_allzerop) := by
  stack_block [0, 0, 0, 0, 0, 0] ends neutral_edge 4

private theorem b18 : BlockCertificate "__malloc_allzerop" 18 (Fn.__malloc_allzerop.instrs_b18 place___malloc_allzerop) := by
  stack_block [0, 0, 0, 0, 0, 0, 0] ends neutral_edge 4

private theorem b19 : BlockCertificate "__malloc_allzerop" 19 (Fn.__malloc_allzerop.instrs_b19 place___malloc_allzerop) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__malloc_allzerop.instrs_b19 place___malloc_allzerop).map) live |>.elim

private theorem b20 : BlockCertificate "__malloc_allzerop" 20 (Fn.__malloc_allzerop.instrs_b20 place___malloc_allzerop) := by
  stack_block [0, 0, 0, 0] ends neutral_edge 4

private theorem b21 : BlockCertificate "__malloc_allzerop" 21 (Fn.__malloc_allzerop.instrs_b21 place___malloc_allzerop) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__malloc_allzerop.instrs_b21 place___malloc_allzerop).map) live |>.elim

private theorem b22 : BlockCertificate "__malloc_allzerop" 22 (Fn.__malloc_allzerop.instrs_b22 place___malloc_allzerop) := by
  stack_block [0, 0, 0] ends neutral_edge 4

private theorem b23 : BlockCertificate "__malloc_allzerop" 23 (Fn.__malloc_allzerop.instrs_b23 place___malloc_allzerop) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__malloc_allzerop.instrs_b23 place___malloc_allzerop).map) live |>.elim

private theorem b24 : BlockCertificate "__malloc_allzerop" 24 (Fn.__malloc_allzerop.instrs_b24 place___malloc_allzerop) := by
  stack_block [0, 0] ends neutral_edge 4

private theorem b25 : BlockCertificate "__malloc_allzerop" 25 (Fn.__malloc_allzerop.instrs_b25 place___malloc_allzerop) := by
  stack_block [0, 0, 0, 0, 0, 0] ends neutral_edge 4

private theorem b26 : BlockCertificate "__malloc_allzerop" 26 (Fn.__malloc_allzerop.instrs_b26 place___malloc_allzerop) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__malloc_allzerop.instrs_b26 place___malloc_allzerop).map) live |>.elim

private theorem b27 : BlockCertificate "__malloc_allzerop" 27 (Fn.__malloc_allzerop.instrs_b27 place___malloc_allzerop) := by
  stack_block [0, 0, 0, 0, 0] ends neutral_edge 4

private theorem b28 : BlockCertificate "__malloc_allzerop" 28 (Fn.__malloc_allzerop.instrs_b28 place___malloc_allzerop) := by
  stack_block [0, 0, 0] ends neutral_edge 4

private theorem b29 : BlockCertificate "__malloc_allzerop" 29 (Fn.__malloc_allzerop.instrs_b29 place___malloc_allzerop) := by
  stack_block [0, 0] ends neutral_edge 4

private theorem b30 : BlockCertificate "__malloc_allzerop" 30 (Fn.__malloc_allzerop.instrs_b30 place___malloc_allzerop) := by
  stack_block [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ends neutral_edge 4

private theorem b31 : BlockCertificate "__malloc_allzerop" 31 (Fn.__malloc_allzerop.instrs_b31 place___malloc_allzerop) := by
  stack_block [0, 0] ends neutral_edge 4

private theorem b32 : BlockCertificate "__malloc_allzerop" 32 (Fn.__malloc_allzerop.instrs_b32 place___malloc_allzerop) := by
  stack_block [0] ends neutral_edge 4

private theorem b33 : BlockCertificate "__malloc_allzerop" 33 (Fn.__malloc_allzerop.instrs_b33 place___malloc_allzerop) := by
  stack_block [0, 0] ends return_edge 4 Fn.__malloc_allzerop.t_b33 place___malloc_allzerop slots 58 59

/-- All generated blocks of `__malloc_allzerop`, in the order used by its image certificate. -/
theorem checked : Sequence "__malloc_allzerop" 0 Fn.__malloc_allzerop.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.cons b19 (.cons b20 (.cons b21 (.cons b22 (.cons b23 (.cons b24 (.cons b25 (.cons b26 (.cons b27 (.cons b28 (.cons b29 (.cons b30 (.cons b31 (.cons b32 (.cons b33 (.nil))))))))))))))))))))))))))))))))))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.MallocAllzerop
