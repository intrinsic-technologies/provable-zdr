import ProvableZdr.Mallocng.ScratchDepth.Interior.Sequence
import ProvableZdr.Llama2c.Img.Fn.__libc_free.Instrs

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.LibcFree
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__libc_free" 0 (Fn.__libc_free.instrs_b0 place___libc_free) := by
  stack_block [0, 0] ends neutral_edge 4

private theorem b1 : BlockCertificate "__libc_free" 1 (Fn.__libc_free.instrs_b1 place___libc_free) := by
  stack_block [0, 8, 8, 16, 24, 32, 40] ends call_edge 65 Fn.__libc_free.t_b1 place___libc_free using Img.code

private theorem b2 : BlockCertificate "__libc_free" 2 (Fn.__libc_free.instrs_b2 place___libc_free) := by
  stack_block [40, 40, 40, 40, 40, 40, 40, 40] ends neutral_edge 4

private theorem b3 : BlockCertificate "__libc_free" 3 (Fn.__libc_free.instrs_b3 place___libc_free) := by
  stack_block [40, 40] ends neutral_edge 4

private theorem b4 : BlockCertificate "__libc_free" 4 (Fn.__libc_free.instrs_b4 place___libc_free) := by
  stack_block [40, 40, 40, 40] ends neutral_edge 4

private theorem b5 : BlockCertificate "__libc_free" 5 (Fn.__libc_free.instrs_b5 place___libc_free) := by
  stack_block [40, 40, 40, 40, 40, 40, 40] ends neutral_edge 4

private theorem b6 : BlockCertificate "__libc_free" 6 (Fn.__libc_free.instrs_b6 place___libc_free) := by
  stack_block [40, 40, 40, 40, 40, 40, 40, 40] ends neutral_edge 4

private theorem b7 : BlockCertificate "__libc_free" 7 (Fn.__libc_free.instrs_b7 place___libc_free) := by
  stack_block [40] ends neutral_edge 4

private theorem b8 : BlockCertificate "__libc_free" 8 (Fn.__libc_free.instrs_b8 place___libc_free) := by
  stack_block [40, 40, 40, 40] ends neutral_edge 4

private theorem b9 : BlockCertificate "__libc_free" 9 (Fn.__libc_free.instrs_b9 place___libc_free) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_free.instrs_b9 place___libc_free).map) live |>.elim

private theorem b10 : BlockCertificate "__libc_free" 10 (Fn.__libc_free.instrs_b10 place___libc_free) := by
  stack_block [40, 40, 40, 40] ends neutral_edge 4

private theorem b11 : BlockCertificate "__libc_free" 11 (Fn.__libc_free.instrs_b11 place___libc_free) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_free.instrs_b11 place___libc_free).map) live |>.elim

private theorem b12 : BlockCertificate "__libc_free" 12 (Fn.__libc_free.instrs_b12 place___libc_free) := by
  stack_block [40, 40] ends neutral_edge 4

private theorem b13 : BlockCertificate "__libc_free" 13 (Fn.__libc_free.instrs_b13 place___libc_free) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_free.instrs_b13 place___libc_free).map) live |>.elim

private theorem b14 : BlockCertificate "__libc_free" 14 (Fn.__libc_free.instrs_b14 place___libc_free) := by
  stack_block [40, 40, 40, 40, 40, 40, 40, 40, 40] ends neutral_edge 4

private theorem b15 : BlockCertificate "__libc_free" 15 (Fn.__libc_free.instrs_b15 place___libc_free) := by
  stack_block [40, 40, 40, 40, 40] ends neutral_edge 4

private theorem b16 : BlockCertificate "__libc_free" 16 (Fn.__libc_free.instrs_b16 place___libc_free) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_free.instrs_b16 place___libc_free).map) live |>.elim

private theorem b17 : BlockCertificate "__libc_free" 17 (Fn.__libc_free.instrs_b17 place___libc_free) := by
  stack_block [40, 40] ends neutral_edge 4

private theorem b18 : BlockCertificate "__libc_free" 18 (Fn.__libc_free.instrs_b18 place___libc_free) := by
  stack_block [40, 40, 40] ends neutral_edge 4

private theorem b19 : BlockCertificate "__libc_free" 19 (Fn.__libc_free.instrs_b19 place___libc_free) := by
  stack_block [40, 40, 40, 40] ends neutral_edge 4

private theorem b20 : BlockCertificate "__libc_free" 20 (Fn.__libc_free.instrs_b20 place___libc_free) := by
  stack_block [40, 40, 40, 40] ends neutral_edge 4

private theorem b21 : BlockCertificate "__libc_free" 21 (Fn.__libc_free.instrs_b21 place___libc_free) := by
  stack_block [40, 32, 24, 16, 8, 0] ends return_edge 67 Fn.__libc_free.t_b21 place___libc_free slots 70 71

private theorem b22 : BlockCertificate "__libc_free" 22 (Fn.__libc_free.instrs_b22 place___libc_free) := by
  stack_block [40, 40] ends neutral_edge 4

private theorem b23 : BlockCertificate "__libc_free" 23 (Fn.__libc_free.instrs_b23 place___libc_free) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_free.instrs_b23 place___libc_free).map) live |>.elim

private theorem b24 : BlockCertificate "__libc_free" 24 (Fn.__libc_free.instrs_b24 place___libc_free) := by
  stack_block [40, 40, 40] ends neutral_edge 4

private theorem b25 : BlockCertificate "__libc_free" 25 (Fn.__libc_free.instrs_b25 place___libc_free) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_free.instrs_b25 place___libc_free).map) live |>.elim

private theorem b26 : BlockCertificate "__libc_free" 26 (Fn.__libc_free.instrs_b26 place___libc_free) := by
  stack_block [40, 40] ends neutral_edge 4

private theorem b27 : BlockCertificate "__libc_free" 27 (Fn.__libc_free.instrs_b27 place___libc_free) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_free.instrs_b27 place___libc_free).map) live |>.elim

private theorem b28 : BlockCertificate "__libc_free" 28 (Fn.__libc_free.instrs_b28 place___libc_free) := by
  stack_block [40, 40] ends neutral_edge 4

private theorem b29 : BlockCertificate "__libc_free" 29 (Fn.__libc_free.instrs_b29 place___libc_free) := by
  stack_block [40, 40, 40, 40] ends neutral_edge 4

private theorem b30 : BlockCertificate "__libc_free" 30 (Fn.__libc_free.instrs_b30 place___libc_free) := by
  stack_block [40, 40, 40] ends call_edge 4 Fn.__libc_free.t_b30 place___libc_free using Img.code

private theorem b31 : BlockCertificate "__libc_free" 31 (Fn.__libc_free.instrs_b31 place___libc_free) := by
  stack_block [40, 40, 40, 40] ends call_edge 4 Fn.__libc_free.t_b31 place___libc_free using Img.code

private theorem b32 : BlockCertificate "__libc_free" 32 (Fn.__libc_free.instrs_b32 place___libc_free) := by
  stack_block [40, 40] ends neutral_edge 4

private theorem b33 : BlockCertificate "__libc_free" 33 (Fn.__libc_free.instrs_b33 place___libc_free) := by
  stack_block [40] ends call_edge 4 Fn.__libc_free.t_b33 place___libc_free using Img.code

private theorem b34 : BlockCertificate "__libc_free" 34 (Fn.__libc_free.instrs_b34 place___libc_free) := by
  stack_block [40, 40, 40, 40, 40] ends call_edge 4 Fn.__libc_free.t_b34 place___libc_free using Img.code

private theorem b35 : BlockCertificate "__libc_free" 35 (Fn.__libc_free.instrs_b35 place___libc_free) := by
  stack_block [40, 40] ends neutral_edge 4

private theorem b36 : BlockCertificate "__libc_free" 36 (Fn.__libc_free.instrs_b36 place___libc_free) := by
  stack_block [40, 40] ends call_edge 4 Fn.__libc_free.t_b36 place___libc_free using Img.code

private theorem b37 : BlockCertificate "__libc_free" 37 (Fn.__libc_free.instrs_b37 place___libc_free) := by
  stack_block [40] ends neutral_edge 4

private theorem b38 : BlockCertificate "__libc_free" 38 (Fn.__libc_free.instrs_b38 place___libc_free) := by
  stack_block [0] ends return_edge 4 Fn.__libc_free.t_b38 place___libc_free slots 56 57

/-- All generated blocks of `__libc_free`, in the order used by its image certificate. -/
theorem checked : Sequence "__libc_free" 0 Fn.__libc_free.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.cons b19 (.cons b20 (.cons b21 (.cons b22 (.cons b23 (.cons b24 (.cons b25 (.cons b26 (.cons b27 (.cons b28 (.cons b29 (.cons b30 (.cons b31 (.cons b32 (.cons b33 (.cons b34 (.cons b35 (.cons b36 (.cons b37 (.cons b38 (.nil)))))))))))))))))))))))))))))))))))))))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.LibcFree
