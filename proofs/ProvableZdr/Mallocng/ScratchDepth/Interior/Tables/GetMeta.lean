import ProvableZdr.Mallocng.ScratchDepth.Interior.Sequence
import ProvableZdr.Llama2c.Img.Fn.get_meta.Instrs

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.GetMeta
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "get_meta" 0 (Fn.get_meta.instrs_b0 place_get_meta) := by
  stack_block [0, 0] ends neutral_edge 4

private theorem b1 : BlockCertificate "get_meta" 1 (Fn.get_meta.instrs_b1 place_get_meta) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.get_meta.instrs_b1 place_get_meta).map) live |>.elim

private theorem b2 : BlockCertificate "get_meta" 2 (Fn.get_meta.instrs_b2 place_get_meta) := by
  stack_block [0, 0, 0, 0, 0, 0, 0] ends neutral_edge 4

private theorem b3 : BlockCertificate "get_meta" 3 (Fn.get_meta.instrs_b3 place_get_meta) := by
  stack_block [0, 0] ends neutral_edge 4

private theorem b4 : BlockCertificate "get_meta" 4 (Fn.get_meta.instrs_b4 place_get_meta) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.get_meta.instrs_b4 place_get_meta).map) live |>.elim

private theorem b5 : BlockCertificate "get_meta" 5 (Fn.get_meta.instrs_b5 place_get_meta) := by
  stack_block [0, 0, 0] ends neutral_edge 4

private theorem b6 : BlockCertificate "get_meta" 6 (Fn.get_meta.instrs_b6 place_get_meta) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.get_meta.instrs_b6 place_get_meta).map) live |>.elim

private theorem b7 : BlockCertificate "get_meta" 7 (Fn.get_meta.instrs_b7 place_get_meta) := by
  stack_block [0, 0, 0, 0, 0, 0, 0, 0] ends neutral_edge 4

private theorem b8 : BlockCertificate "get_meta" 8 (Fn.get_meta.instrs_b8 place_get_meta) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.get_meta.instrs_b8 place_get_meta).map) live |>.elim

private theorem b9 : BlockCertificate "get_meta" 9 (Fn.get_meta.instrs_b9 place_get_meta) := by
  stack_block [0, 0, 0, 0] ends neutral_edge 4

private theorem b10 : BlockCertificate "get_meta" 10 (Fn.get_meta.instrs_b10 place_get_meta) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.get_meta.instrs_b10 place_get_meta).map) live |>.elim

private theorem b11 : BlockCertificate "get_meta" 11 (Fn.get_meta.instrs_b11 place_get_meta) := by
  stack_block [0, 0, 0] ends neutral_edge 4

private theorem b12 : BlockCertificate "get_meta" 12 (Fn.get_meta.instrs_b12 place_get_meta) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.get_meta.instrs_b12 place_get_meta).map) live |>.elim

private theorem b13 : BlockCertificate "get_meta" 13 (Fn.get_meta.instrs_b13 place_get_meta) := by
  stack_block [0, 0, 0] ends neutral_edge 4

private theorem b14 : BlockCertificate "get_meta" 14 (Fn.get_meta.instrs_b14 place_get_meta) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.get_meta.instrs_b14 place_get_meta).map) live |>.elim

private theorem b15 : BlockCertificate "get_meta" 15 (Fn.get_meta.instrs_b15 place_get_meta) := by
  stack_block [0, 0, 0, 0, 0] ends neutral_edge 4

private theorem b16 : BlockCertificate "get_meta" 16 (Fn.get_meta.instrs_b16 place_get_meta) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.get_meta.instrs_b16 place_get_meta).map) live |>.elim

private theorem b17 : BlockCertificate "get_meta" 17 (Fn.get_meta.instrs_b17 place_get_meta) := by
  stack_block [0, 0, 0, 0, 0, 0] ends neutral_edge 4

private theorem b18 : BlockCertificate "get_meta" 18 (Fn.get_meta.instrs_b18 place_get_meta) := by
  stack_block [0, 0, 0, 0, 0, 0, 0] ends neutral_edge 4

private theorem b19 : BlockCertificate "get_meta" 19 (Fn.get_meta.instrs_b19 place_get_meta) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.get_meta.instrs_b19 place_get_meta).map) live |>.elim

private theorem b20 : BlockCertificate "get_meta" 20 (Fn.get_meta.instrs_b20 place_get_meta) := by
  stack_block [0, 0, 0, 0] ends neutral_edge 4

private theorem b21 : BlockCertificate "get_meta" 21 (Fn.get_meta.instrs_b21 place_get_meta) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.get_meta.instrs_b21 place_get_meta).map) live |>.elim

private theorem b22 : BlockCertificate "get_meta" 22 (Fn.get_meta.instrs_b22 place_get_meta) := by
  stack_block [0, 0, 0] ends neutral_edge 4

private theorem b23 : BlockCertificate "get_meta" 23 (Fn.get_meta.instrs_b23 place_get_meta) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.get_meta.instrs_b23 place_get_meta).map) live |>.elim

private theorem b24 : BlockCertificate "get_meta" 24 (Fn.get_meta.instrs_b24 place_get_meta) := by
  stack_block [0, 0] ends neutral_edge 4

private theorem b25 : BlockCertificate "get_meta" 25 (Fn.get_meta.instrs_b25 place_get_meta) := by
  stack_block [0, 0, 0, 0, 0, 0, 0] ends neutral_edge 4

private theorem b26 : BlockCertificate "get_meta" 26 (Fn.get_meta.instrs_b26 place_get_meta) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.get_meta.instrs_b26 place_get_meta).map) live |>.elim

private theorem b27 : BlockCertificate "get_meta" 27 (Fn.get_meta.instrs_b27 place_get_meta) := by
  stack_block [0] ends return_edge 4 Fn.get_meta.t_b27 place_get_meta slots 56 57

/-- All generated blocks of `get_meta`, in the order used by its image certificate. -/
theorem checked : Sequence "get_meta" 0 Fn.get_meta.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.cons b19 (.cons b20 (.cons b21 (.cons b22 (.cons b23 (.cons b24 (.cons b25 (.cons b26 (.cons b27 (.nil))))))))))))))))))))))))))))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.GetMeta
