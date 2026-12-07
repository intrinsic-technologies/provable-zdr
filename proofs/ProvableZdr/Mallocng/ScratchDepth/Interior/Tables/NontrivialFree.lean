import ProvableZdr.Mallocng.ScratchDepth.Interior.Sequence
import ProvableZdr.Llama2c.Img.Fn.nontrivial_free.Instrs

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.NontrivialFree
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "nontrivial_free" 0 (Fn.nontrivial_free.instrs_b0 place_nontrivial_free) := by
  stack_block [0, 8, 8, 8, 8, 8, 8, 8, 24, 24, 24, 24, 24] ends neutral_edge 69

private theorem b1 : BlockCertificate "nontrivial_free" 1 (Fn.nontrivial_free.instrs_b1 place_nontrivial_free) := by
  stack_block [24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24] ends neutral_edge 4

private theorem b2 : BlockCertificate "nontrivial_free" 2 (Fn.nontrivial_free.instrs_b2 place_nontrivial_free) := by
  stack_block [24, 24] ends neutral_edge 4

private theorem b3 : BlockCertificate "nontrivial_free" 3 (Fn.nontrivial_free.instrs_b3 place_nontrivial_free) := by
  stack_block [24, 24] ends neutral_edge 4

private theorem b4 : BlockCertificate "nontrivial_free" 4 (Fn.nontrivial_free.instrs_b4 place_nontrivial_free) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.nontrivial_free.instrs_b4 place_nontrivial_free).map) live |>.elim

private theorem b5 : BlockCertificate "nontrivial_free" 5 (Fn.nontrivial_free.instrs_b5 place_nontrivial_free) := by
  stack_block [24, 24, 24, 24] ends neutral_edge 4

private theorem b6 : BlockCertificate "nontrivial_free" 6 (Fn.nontrivial_free.instrs_b6 place_nontrivial_free) := by
  stack_block [24, 24] ends neutral_edge 4

private theorem b7 : BlockCertificate "nontrivial_free" 7 (Fn.nontrivial_free.instrs_b7 place_nontrivial_free) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.nontrivial_free.instrs_b7 place_nontrivial_free).map) live |>.elim

private theorem b8 : BlockCertificate "nontrivial_free" 8 (Fn.nontrivial_free.instrs_b8 place_nontrivial_free) := by
  stack_block [24, 24] ends neutral_edge 4

private theorem b9 : BlockCertificate "nontrivial_free" 9 (Fn.nontrivial_free.instrs_b9 place_nontrivial_free) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.nontrivial_free.instrs_b9 place_nontrivial_free).map) live |>.elim

private theorem b10 : BlockCertificate "nontrivial_free" 10 (Fn.nontrivial_free.instrs_b10 place_nontrivial_free) := by
  stack_block [24, 24, 24, 24] ends neutral_edge 4

private theorem b11 : BlockCertificate "nontrivial_free" 11 (Fn.nontrivial_free.instrs_b11 place_nontrivial_free) := by
  stack_block [24, 24, 24, 24, 24, 24] ends neutral_edge 4

private theorem b12 : BlockCertificate "nontrivial_free" 12 (Fn.nontrivial_free.instrs_b12 place_nontrivial_free) := by
  stack_block [24, 24, 24] ends neutral_edge 4

private theorem b13 : BlockCertificate "nontrivial_free" 13 (Fn.nontrivial_free.instrs_b13 place_nontrivial_free) := by
  stack_block [24, 8, 0] ends return_edge 58 Fn.nontrivial_free.t_b13 place_nontrivial_free slots 61 62

private theorem b14 : BlockCertificate "nontrivial_free" 14 (Fn.nontrivial_free.instrs_b14 place_nontrivial_free) := by
  stack_block [24, 24] ends neutral_edge 4

private theorem b15 : BlockCertificate "nontrivial_free" 15 (Fn.nontrivial_free.instrs_b15 place_nontrivial_free) := by
  stack_block [24, 24, 24] ends neutral_edge 4

private theorem b16 : BlockCertificate "nontrivial_free" 16 (Fn.nontrivial_free.instrs_b16 place_nontrivial_free) := by
  stack_block [24, 24, 24] ends neutral_edge 4

private theorem b17 : BlockCertificate "nontrivial_free" 17 (Fn.nontrivial_free.instrs_b17 place_nontrivial_free) := by
  stack_block [24, 24] ends neutral_edge 4

private theorem b18 : BlockCertificate "nontrivial_free" 18 (Fn.nontrivial_free.instrs_b18 place_nontrivial_free) := by
  stack_block [24, 24, 24, 24, 24, 24, 24, 24, 24] ends neutral_edge 4

private theorem b19 : BlockCertificate "nontrivial_free" 19 (Fn.nontrivial_free.instrs_b19 place_nontrivial_free) := by
  stack_block [24, 24] ends neutral_edge 4

private theorem b20 : BlockCertificate "nontrivial_free" 20 (Fn.nontrivial_free.instrs_b20 place_nontrivial_free) := by
  stack_block [24, 24] ends neutral_edge 4

private theorem b21 : BlockCertificate "nontrivial_free" 21 (Fn.nontrivial_free.instrs_b21 place_nontrivial_free) := by
  stack_block [24, 24] ends neutral_edge 4

private theorem b22 : BlockCertificate "nontrivial_free" 22 (Fn.nontrivial_free.instrs_b22 place_nontrivial_free) := by
  stack_block [24] ends neutral_edge 4

private theorem b23 : BlockCertificate "nontrivial_free" 23 (Fn.nontrivial_free.instrs_b23 place_nontrivial_free) := by
  stack_block [24, 24] ends neutral_edge 4

private theorem b24 : BlockCertificate "nontrivial_free" 24 (Fn.nontrivial_free.instrs_b24 place_nontrivial_free) := by
  stack_block [24, 24, 24] ends neutral_edge 4

private theorem b25 : BlockCertificate "nontrivial_free" 25 (Fn.nontrivial_free.instrs_b25 place_nontrivial_free) := by
  stack_block [24, 24] ends neutral_edge 4

private theorem b26 : BlockCertificate "nontrivial_free" 26 (Fn.nontrivial_free.instrs_b26 place_nontrivial_free) := by
  stack_block [24, 24, 24, 24] ends neutral_edge 4

private theorem b27 : BlockCertificate "nontrivial_free" 27 (Fn.nontrivial_free.instrs_b27 place_nontrivial_free) := by
  stack_block [24] ends neutral_edge 4

private theorem b28 : BlockCertificate "nontrivial_free" 28 (Fn.nontrivial_free.instrs_b28 place_nontrivial_free) := by
  stack_block [24, 24] ends neutral_edge 4

private theorem b29 : BlockCertificate "nontrivial_free" 29 (Fn.nontrivial_free.instrs_b29 place_nontrivial_free) := by
  stack_block [24, 24, 24] ends neutral_edge 4

private theorem b30 : BlockCertificate "nontrivial_free" 30 (Fn.nontrivial_free.instrs_b30 place_nontrivial_free) := by
  stack_block [24, 24, 24, 24, 24] ends neutral_edge 4

private theorem b31 : BlockCertificate "nontrivial_free" 31 (Fn.nontrivial_free.instrs_b31 place_nontrivial_free) := by
  stack_block [24, 24] ends neutral_edge 4

private theorem b32 : BlockCertificate "nontrivial_free" 32 (Fn.nontrivial_free.instrs_b32 place_nontrivial_free) := by
  stack_block [24, 24] ends neutral_edge 4

private theorem b33 : BlockCertificate "nontrivial_free" 33 (Fn.nontrivial_free.instrs_b33 place_nontrivial_free) := by
  stack_block [24, 24] ends neutral_edge 4

private theorem b34 : BlockCertificate "nontrivial_free" 34 (Fn.nontrivial_free.instrs_b34 place_nontrivial_free) := by
  stack_block [24] ends neutral_edge 4

private theorem b35 : BlockCertificate "nontrivial_free" 35 (Fn.nontrivial_free.instrs_b35 place_nontrivial_free) := by
  stack_block [24, 24, 24] ends neutral_edge 4

private theorem b36 : BlockCertificate "nontrivial_free" 36 (Fn.nontrivial_free.instrs_b36 place_nontrivial_free) := by
  stack_block [24] ends neutral_edge 4

private theorem b37 : BlockCertificate "nontrivial_free" 37 (Fn.nontrivial_free.instrs_b37 place_nontrivial_free) := by
  stack_block [24, 24] ends neutral_edge 4

private theorem b38 : BlockCertificate "nontrivial_free" 38 (Fn.nontrivial_free.instrs_b38 place_nontrivial_free) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.nontrivial_free.instrs_b38 place_nontrivial_free).map) live |>.elim

private theorem b39 : BlockCertificate "nontrivial_free" 39 (Fn.nontrivial_free.instrs_b39 place_nontrivial_free) := by
  stack_block [24, 24, 24, 24] ends neutral_edge 4

private theorem b40 : BlockCertificate "nontrivial_free" 40 (Fn.nontrivial_free.instrs_b40 place_nontrivial_free) := by
  stack_block [24, 24, 24, 24, 24, 24, 24] ends neutral_edge 4

private theorem b41 : BlockCertificate "nontrivial_free" 41 (Fn.nontrivial_free.instrs_b41 place_nontrivial_free) := by
  stack_block [24, 24, 24, 24] ends neutral_edge 4

private theorem b42 : BlockCertificate "nontrivial_free" 42 (Fn.nontrivial_free.instrs_b42 place_nontrivial_free) := by
  stack_block [24, 24, 24, 24, 24] ends neutral_edge 4

private theorem b43 : BlockCertificate "nontrivial_free" 43 (Fn.nontrivial_free.instrs_b43 place_nontrivial_free) := by
  stack_block [24, 24, 24, 24] ends neutral_edge 4

private theorem b44 : BlockCertificate "nontrivial_free" 44 (Fn.nontrivial_free.instrs_b44 place_nontrivial_free) := by
  stack_block [24, 24, 24] ends neutral_edge 4

private theorem b45 : BlockCertificate "nontrivial_free" 45 (Fn.nontrivial_free.instrs_b45 place_nontrivial_free) := by
  stack_block [24, 24] ends neutral_edge 4

private theorem b46 : BlockCertificate "nontrivial_free" 46 (Fn.nontrivial_free.instrs_b46 place_nontrivial_free) := by
  stack_block [24, 24, 24, 24] ends neutral_edge 4

private theorem b47 : BlockCertificate "nontrivial_free" 47 (Fn.nontrivial_free.instrs_b47 place_nontrivial_free) := by
  stack_block [24, 24, 24, 24] ends neutral_edge 4

private theorem b48 : BlockCertificate "nontrivial_free" 48 (Fn.nontrivial_free.instrs_b48 place_nontrivial_free) := by
  stack_block [24, 24, 24] ends neutral_edge 4

private theorem b49 : BlockCertificate "nontrivial_free" 49 (Fn.nontrivial_free.instrs_b49 place_nontrivial_free) := by
  stack_block [24, 24, 24] ends neutral_edge 4

private theorem b50 : BlockCertificate "nontrivial_free" 50 (Fn.nontrivial_free.instrs_b50 place_nontrivial_free) := by
  stack_block [24, 24, 24, 24, 24, 24, 24] ends neutral_edge 4

private theorem b51 : BlockCertificate "nontrivial_free" 51 (Fn.nontrivial_free.instrs_b51 place_nontrivial_free) := by
  stack_block [24, 24, 24, 24, 24, 24, 24] ends neutral_edge 4

private theorem b52 : BlockCertificate "nontrivial_free" 52 (Fn.nontrivial_free.instrs_b52 place_nontrivial_free) := by
  stack_block [24, 24, 24] ends neutral_edge 4

private theorem b53 : BlockCertificate "nontrivial_free" 53 (Fn.nontrivial_free.instrs_b53 place_nontrivial_free) := by
  stack_block [24, 24, 24] ends neutral_edge 4

private theorem b54 : BlockCertificate "nontrivial_free" 54 (Fn.nontrivial_free.instrs_b54 place_nontrivial_free) := by
  stack_block [24, 24, 24] ends neutral_edge 4

private theorem b55 : BlockCertificate "nontrivial_free" 55 (Fn.nontrivial_free.instrs_b55 place_nontrivial_free) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.nontrivial_free.instrs_b55 place_nontrivial_free).map) live |>.elim

private theorem b56 : BlockCertificate "nontrivial_free" 56 (Fn.nontrivial_free.instrs_b56 place_nontrivial_free) := by
  stack_block [24, 24, 24, 24, 24, 24, 24] ends neutral_edge 4

private theorem b57 : BlockCertificate "nontrivial_free" 57 (Fn.nontrivial_free.instrs_b57 place_nontrivial_free) := by
  stack_block [24, 24, 24, 24, 24, 24, 24] ends neutral_edge 4

private theorem b58 : BlockCertificate "nontrivial_free" 58 (Fn.nontrivial_free.instrs_b58 place_nontrivial_free) := by
  stack_block [24, 24, 24] ends neutral_edge 4

private theorem b59 : BlockCertificate "nontrivial_free" 59 (Fn.nontrivial_free.instrs_b59 place_nontrivial_free) := by
  stack_block [24, 24, 24] ends neutral_edge 4

private theorem b60 : BlockCertificate "nontrivial_free" 60 (Fn.nontrivial_free.instrs_b60 place_nontrivial_free) := by
  stack_block [24, 24, 24] ends neutral_edge 4

private theorem b61 : BlockCertificate "nontrivial_free" 61 (Fn.nontrivial_free.instrs_b61 place_nontrivial_free) := by
  stack_block [24, 24] ends neutral_edge 4

private theorem b62 : BlockCertificate "nontrivial_free" 62 (Fn.nontrivial_free.instrs_b62 place_nontrivial_free) := by
  stack_block [24, 24] ends neutral_edge 4

private theorem b63 : BlockCertificate "nontrivial_free" 63 (Fn.nontrivial_free.instrs_b63 place_nontrivial_free) := by
  stack_block [24, 24, 24, 24] ends call_edge 4 Fn.nontrivial_free.t_b63 place_nontrivial_free using Img.code

private theorem b64 : BlockCertificate "nontrivial_free" 64 (Fn.nontrivial_free.instrs_b64 place_nontrivial_free) := by
  stack_block [24, 24, 24, 24, 24, 24] ends call_edge 4 Fn.nontrivial_free.t_b64 place_nontrivial_free using Img.code

private theorem b65 : BlockCertificate "nontrivial_free" 65 (Fn.nontrivial_free.instrs_b65 place_nontrivial_free) := by
  stack_block [24, 24] ends neutral_edge 4

private theorem b66 : BlockCertificate "nontrivial_free" 66 (Fn.nontrivial_free.instrs_b66 place_nontrivial_free) := by
  stack_block [24, 24, 24] ends neutral_edge 4

private theorem b67 : BlockCertificate "nontrivial_free" 67 (Fn.nontrivial_free.instrs_b67 place_nontrivial_free) := by
  stack_block [24, 24, 24] ends neutral_edge 4

/-- All generated blocks of `nontrivial_free`, in the order used by its image certificate. -/
theorem checked : Sequence "nontrivial_free" 0 Fn.nontrivial_free.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.cons b19 (.cons b20 (.cons b21 (.cons b22 (.cons b23 (.cons b24 (.cons b25 (.cons b26 (.cons b27 (.cons b28 (.cons b29 (.cons b30 (.cons b31 (.cons b32 (.cons b33 (.cons b34 (.cons b35 (.cons b36 (.cons b37 (.cons b38 (.cons b39 (.cons b40 (.cons b41 (.cons b42 (.cons b43 (.cons b44 (.cons b45 (.cons b46 (.cons b47 (.cons b48 (.cons b49 (.cons b50 (.cons b51 (.cons b52 (.cons b53 (.cons b54 (.cons b55 (.cons b56 (.cons b57 (.cons b58 (.cons b59 (.cons b60 (.cons b61 (.cons b62 (.cons b63 (.cons b64 (.cons b65 (.cons b66 (.cons b67 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.NontrivialFree
