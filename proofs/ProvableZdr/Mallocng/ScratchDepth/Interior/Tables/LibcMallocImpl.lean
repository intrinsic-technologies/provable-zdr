import ProvableZdr.Mallocng.ScratchDepth.Interior.Sequence
import ProvableZdr.Llama2c.Img.Fn.__libc_malloc_impl.Instrs

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.LibcMallocImpl
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__libc_malloc_impl" 0 (Fn.__libc_malloc_impl.instrs_b0 place___libc_malloc_impl) := by
  stack_block [0, 0, 8, 16, 24, 32, 40, 48, 72, 72] ends neutral_edge 69

private theorem b1 : BlockCertificate "__libc_malloc_impl" 1 (Fn.__libc_malloc_impl.instrs_b1 place___libc_malloc_impl) := by
  stack_block [72, 72, 72] ends neutral_edge 4

private theorem b2 : BlockCertificate "__libc_malloc_impl" 2 (Fn.__libc_malloc_impl.instrs_b2 place___libc_malloc_impl) := by
  stack_block [72, 72, 72, 72, 72] ends neutral_edge 4

private theorem b3 : BlockCertificate "__libc_malloc_impl" 3 (Fn.__libc_malloc_impl.instrs_b3 place___libc_malloc_impl) := by
  stack_block [72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72] ends neutral_edge 4

private theorem b4 : BlockCertificate "__libc_malloc_impl" 4 (Fn.__libc_malloc_impl.instrs_b4 place___libc_malloc_impl) := by
  stack_block [72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72] ends neutral_edge 4

private theorem b5 : BlockCertificate "__libc_malloc_impl" 5 (Fn.__libc_malloc_impl.instrs_b5 place___libc_malloc_impl) := by
  stack_block [72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72] ends neutral_edge 4

private theorem b6 : BlockCertificate "__libc_malloc_impl" 6 (Fn.__libc_malloc_impl.instrs_b6 place___libc_malloc_impl) := by
  stack_block [72] ends neutral_edge 4

private theorem b7 : BlockCertificate "__libc_malloc_impl" 7 (Fn.__libc_malloc_impl.instrs_b7 place___libc_malloc_impl) := by
  stack_block [72] ends neutral_edge 4

private theorem b8 : BlockCertificate "__libc_malloc_impl" 8 (Fn.__libc_malloc_impl.instrs_b8 place___libc_malloc_impl) := by
  stack_block [72, 72, 72, 72] ends neutral_edge 4

private theorem b9 : BlockCertificate "__libc_malloc_impl" 9 (Fn.__libc_malloc_impl.instrs_b9 place___libc_malloc_impl) := by
  stack_block [72, 72, 72, 72] ends neutral_edge 4

private theorem b10 : BlockCertificate "__libc_malloc_impl" 10 (Fn.__libc_malloc_impl.instrs_b10 place___libc_malloc_impl) := by
  stack_block [72, 72] ends neutral_edge 4

private theorem b11 : BlockCertificate "__libc_malloc_impl" 11 (Fn.__libc_malloc_impl.instrs_b11 place___libc_malloc_impl) := by
  stack_block [72, 72] ends neutral_edge 4

private theorem b12 : BlockCertificate "__libc_malloc_impl" 12 (Fn.__libc_malloc_impl.instrs_b12 place___libc_malloc_impl) := by
  stack_block [72, 72] ends neutral_edge 4

private theorem b13 : BlockCertificate "__libc_malloc_impl" 13 (Fn.__libc_malloc_impl.instrs_b13 place___libc_malloc_impl) := by
  stack_block [72, 72] ends neutral_edge 4

private theorem b14 : BlockCertificate "__libc_malloc_impl" 14 (Fn.__libc_malloc_impl.instrs_b14 place___libc_malloc_impl) := by
  stack_block [72, 72] ends neutral_edge 4

private theorem b15 : BlockCertificate "__libc_malloc_impl" 15 (Fn.__libc_malloc_impl.instrs_b15 place___libc_malloc_impl) := by
  stack_block [72, 72, 72, 72, 72, 72, 72] ends neutral_edge 4

private theorem b16 : BlockCertificate "__libc_malloc_impl" 16 (Fn.__libc_malloc_impl.instrs_b16 place___libc_malloc_impl) := by
  stack_block [72, 72, 72] ends neutral_edge 4

private theorem b17 : BlockCertificate "__libc_malloc_impl" 17 (Fn.__libc_malloc_impl.instrs_b17 place___libc_malloc_impl) := by
  stack_block [72, 72] ends neutral_edge 4

private theorem b18 : BlockCertificate "__libc_malloc_impl" 18 (Fn.__libc_malloc_impl.instrs_b18 place___libc_malloc_impl) := by
  stack_block [72, 72, 72, 72] ends call_edge 4 Fn.__libc_malloc_impl.t_b18 place___libc_malloc_impl using Img.code

private theorem b19 : BlockCertificate "__libc_malloc_impl" 19 (Fn.__libc_malloc_impl.instrs_b19 place___libc_malloc_impl) := by
  stack_block [72, 72, 72, 72] ends neutral_edge 4

private theorem b20 : BlockCertificate "__libc_malloc_impl" 20 (Fn.__libc_malloc_impl.instrs_b20 place___libc_malloc_impl) := by
  stack_block [72, 72, 72, 72] ends neutral_edge 4

private theorem b21 : BlockCertificate "__libc_malloc_impl" 21 (Fn.__libc_malloc_impl.instrs_b21 place___libc_malloc_impl) := by
  stack_block [72] ends call_edge 4 Fn.__libc_malloc_impl.t_b21 place___libc_malloc_impl using Img.code

private theorem b22 : BlockCertificate "__libc_malloc_impl" 22 (Fn.__libc_malloc_impl.instrs_b22 place___libc_malloc_impl) := by
  stack_block [72] ends neutral_edge 4

private theorem b23 : BlockCertificate "__libc_malloc_impl" 23 (Fn.__libc_malloc_impl.instrs_b23 place___libc_malloc_impl) := by
  stack_block [72, 72] ends neutral_edge 4

private theorem b24 : BlockCertificate "__libc_malloc_impl" 24 (Fn.__libc_malloc_impl.instrs_b24 place___libc_malloc_impl) := by
  stack_block [72, 72, 72, 72, 72, 72, 72, 72] ends call_edge 4 Fn.__libc_malloc_impl.t_b24 place___libc_malloc_impl using Img.code

private theorem b25 : BlockCertificate "__libc_malloc_impl" 25 (Fn.__libc_malloc_impl.instrs_b25 place___libc_malloc_impl) := by
  stack_block [72, 72, 72] ends neutral_edge 4

private theorem b26 : BlockCertificate "__libc_malloc_impl" 26 (Fn.__libc_malloc_impl.instrs_b26 place___libc_malloc_impl) := by
  stack_block [72, 72, 72, 72] ends neutral_edge 4

private theorem b27 : BlockCertificate "__libc_malloc_impl" 27 (Fn.__libc_malloc_impl.instrs_b27 place___libc_malloc_impl) := by
  stack_block [72, 72, 72, 72] ends neutral_edge 4

private theorem b28 : BlockCertificate "__libc_malloc_impl" 28 (Fn.__libc_malloc_impl.instrs_b28 place___libc_malloc_impl) := by
  stack_block [72, 72] ends call_edge 4 Fn.__libc_malloc_impl.t_b28 place___libc_malloc_impl using Img.code

private theorem b29 : BlockCertificate "__libc_malloc_impl" 29 (Fn.__libc_malloc_impl.instrs_b29 place___libc_malloc_impl) := by
  stack_block [72, 72, 72] ends neutral_edge 4

private theorem b30 : BlockCertificate "__libc_malloc_impl" 30 (Fn.__libc_malloc_impl.instrs_b30 place___libc_malloc_impl) := by
  stack_block [72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72] ends neutral_edge 4

private theorem b31 : BlockCertificate "__libc_malloc_impl" 31 (Fn.__libc_malloc_impl.instrs_b31 place___libc_malloc_impl) := by
  stack_block [72, 72] ends call_edge 4 Fn.__libc_malloc_impl.t_b31 place___libc_malloc_impl using Img.code

private theorem b32 : BlockCertificate "__libc_malloc_impl" 32 (Fn.__libc_malloc_impl.instrs_b32 place___libc_malloc_impl) := by
  stack_block [72] ends neutral_edge 4

private theorem b33 : BlockCertificate "__libc_malloc_impl" 33 (Fn.__libc_malloc_impl.instrs_b33 place___libc_malloc_impl) := by
  stack_block [72, 72, 72] ends neutral_edge 4

private theorem b34 : BlockCertificate "__libc_malloc_impl" 34 (Fn.__libc_malloc_impl.instrs_b34 place___libc_malloc_impl) := by
  stack_block [72, 72, 72] ends neutral_edge 4

private theorem b35 : BlockCertificate "__libc_malloc_impl" 35 (Fn.__libc_malloc_impl.instrs_b35 place___libc_malloc_impl) := by
  stack_block [72, 72] ends neutral_edge 4

private theorem b36 : BlockCertificate "__libc_malloc_impl" 36 (Fn.__libc_malloc_impl.instrs_b36 place___libc_malloc_impl) := by
  stack_block [72, 72] ends neutral_edge 4

private theorem b37 : BlockCertificate "__libc_malloc_impl" 37 (Fn.__libc_malloc_impl.instrs_b37 place___libc_malloc_impl) := by
  stack_block [72, 72] ends call_edge 4 Fn.__libc_malloc_impl.t_b37 place___libc_malloc_impl using Img.code

private theorem b38 : BlockCertificate "__libc_malloc_impl" 38 (Fn.__libc_malloc_impl.instrs_b38 place___libc_malloc_impl) := by
  stack_block [72, 72, 72] ends call_edge 4 Fn.__libc_malloc_impl.t_b38 place___libc_malloc_impl using Img.code

private theorem b39 : BlockCertificate "__libc_malloc_impl" 39 (Fn.__libc_malloc_impl.instrs_b39 place___libc_malloc_impl) := by
  stack_block [72] ends neutral_edge 4

private theorem b40 : BlockCertificate "__libc_malloc_impl" 40 (Fn.__libc_malloc_impl.instrs_b40 place___libc_malloc_impl) := by
  stack_block [72, 72, 72] ends call_edge 4 Fn.__libc_malloc_impl.t_b40 place___libc_malloc_impl using Img.code

private theorem b41 : BlockCertificate "__libc_malloc_impl" 41 (Fn.__libc_malloc_impl.instrs_b41 place___libc_malloc_impl) := by
  stack_block [72, 72] ends neutral_edge 4

private theorem b42 : BlockCertificate "__libc_malloc_impl" 42 (Fn.__libc_malloc_impl.instrs_b42 place___libc_malloc_impl) := by
  stack_block [72, 72, 72] ends neutral_edge 4

private theorem b43 : BlockCertificate "__libc_malloc_impl" 43 (Fn.__libc_malloc_impl.instrs_b43 place___libc_malloc_impl) := by
  stack_block [72, 72] ends neutral_edge 4

private theorem b44 : BlockCertificate "__libc_malloc_impl" 44 (Fn.__libc_malloc_impl.instrs_b44 place___libc_malloc_impl) := by
  stack_block [72, 72, 72, 72] ends neutral_edge 4

private theorem b45 : BlockCertificate "__libc_malloc_impl" 45 (Fn.__libc_malloc_impl.instrs_b45 place___libc_malloc_impl) := by
  stack_block [72, 72] ends neutral_edge 4

private theorem b46 : BlockCertificate "__libc_malloc_impl" 46 (Fn.__libc_malloc_impl.instrs_b46 place___libc_malloc_impl) := by
  stack_block [72, 72, 72, 72, 72] ends neutral_edge 4

private theorem b47 : BlockCertificate "__libc_malloc_impl" 47 (Fn.__libc_malloc_impl.instrs_b47 place___libc_malloc_impl) := by
  stack_block [72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72] ends neutral_edge 4

private theorem b48 : BlockCertificate "__libc_malloc_impl" 48 (Fn.__libc_malloc_impl.instrs_b48 place___libc_malloc_impl) := by
  stack_block [72, 72] ends call_edge 4 Fn.__libc_malloc_impl.t_b48 place___libc_malloc_impl using Img.code

private theorem b49 : BlockCertificate "__libc_malloc_impl" 49 (Fn.__libc_malloc_impl.instrs_b49 place___libc_malloc_impl) := by
  stack_block [72, 72] ends neutral_edge 4

private theorem b50 : BlockCertificate "__libc_malloc_impl" 50 (Fn.__libc_malloc_impl.instrs_b50 place___libc_malloc_impl) := by
  stack_block [72, 72] ends neutral_edge 4

private theorem b51 : BlockCertificate "__libc_malloc_impl" 51 (Fn.__libc_malloc_impl.instrs_b51 place___libc_malloc_impl) := by
  stack_block [72, 72, 72, 72] ends neutral_edge 4

private theorem b52 : BlockCertificate "__libc_malloc_impl" 52 (Fn.__libc_malloc_impl.instrs_b52 place___libc_malloc_impl) := by
  stack_block [72, 72] ends neutral_edge 4

private theorem b53 : BlockCertificate "__libc_malloc_impl" 53 (Fn.__libc_malloc_impl.instrs_b53 place___libc_malloc_impl) := by
  stack_block [72, 72] ends call_edge 4 Fn.__libc_malloc_impl.t_b53 place___libc_malloc_impl using Img.code

private theorem b54 : BlockCertificate "__libc_malloc_impl" 54 (Fn.__libc_malloc_impl.instrs_b54 place___libc_malloc_impl) := by
  stack_block [72] ends neutral_edge 4

private theorem b55 : BlockCertificate "__libc_malloc_impl" 55 (Fn.__libc_malloc_impl.instrs_b55 place___libc_malloc_impl) := by
  stack_block [72, 72, 72, 72, 72, 72, 72] ends neutral_edge 4

private theorem b56 : BlockCertificate "__libc_malloc_impl" 56 (Fn.__libc_malloc_impl.instrs_b56 place___libc_malloc_impl) := by
  stack_block [72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72] ends neutral_edge 4

private theorem b57 : BlockCertificate "__libc_malloc_impl" 57 (Fn.__libc_malloc_impl.instrs_b57 place___libc_malloc_impl) := by
  stack_block [72, 72, 72] ends neutral_edge 4

private theorem b58 : BlockCertificate "__libc_malloc_impl" 58 (Fn.__libc_malloc_impl.instrs_b58 place___libc_malloc_impl) := by
  stack_block [72, 72] ends neutral_edge 4

private theorem b59 : BlockCertificate "__libc_malloc_impl" 59 (Fn.__libc_malloc_impl.instrs_b59 place___libc_malloc_impl) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_malloc_impl.instrs_b59 place___libc_malloc_impl).map) live |>.elim

private theorem b60 : BlockCertificate "__libc_malloc_impl" 60 (Fn.__libc_malloc_impl.instrs_b60 place___libc_malloc_impl) := by
  stack_block [72, 72, 72] ends neutral_edge 4

private theorem b61 : BlockCertificate "__libc_malloc_impl" 61 (Fn.__libc_malloc_impl.instrs_b61 place___libc_malloc_impl) := by
  stack_block [72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72] ends neutral_edge 4

private theorem b62 : BlockCertificate "__libc_malloc_impl" 62 (Fn.__libc_malloc_impl.instrs_b62 place___libc_malloc_impl) := by
  stack_block [72, 72, 72, 72, 72] ends neutral_edge 4

private theorem b63 : BlockCertificate "__libc_malloc_impl" 63 (Fn.__libc_malloc_impl.instrs_b63 place___libc_malloc_impl) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_malloc_impl.instrs_b63 place___libc_malloc_impl).map) live |>.elim

private theorem b64 : BlockCertificate "__libc_malloc_impl" 64 (Fn.__libc_malloc_impl.instrs_b64 place___libc_malloc_impl) := by
  stack_block [72, 72] ends neutral_edge 4

private theorem b65 : BlockCertificate "__libc_malloc_impl" 65 (Fn.__libc_malloc_impl.instrs_b65 place___libc_malloc_impl) := by
  stack_block [72, 72, 72, 72, 72, 72] ends neutral_edge 4

private theorem b66 : BlockCertificate "__libc_malloc_impl" 66 (Fn.__libc_malloc_impl.instrs_b66 place___libc_malloc_impl) := by
  stack_block [72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72] ends neutral_edge 4

private theorem b67 : BlockCertificate "__libc_malloc_impl" 67 (Fn.__libc_malloc_impl.instrs_b67 place___libc_malloc_impl) := by
  stack_block [72, 72, 72, 72, 72, 72] ends neutral_edge 4

private theorem b68 : BlockCertificate "__libc_malloc_impl" 68 (Fn.__libc_malloc_impl.instrs_b68 place___libc_malloc_impl) := by
  stack_block [72, 72, 72] ends neutral_edge 4

private theorem b69 : BlockCertificate "__libc_malloc_impl" 69 (Fn.__libc_malloc_impl.instrs_b69 place___libc_malloc_impl) := by
  stack_block [72, 72, 72] ends neutral_edge 4

private theorem b70 : BlockCertificate "__libc_malloc_impl" 70 (Fn.__libc_malloc_impl.instrs_b70 place___libc_malloc_impl) := by
  stack_block [72, 48, 40, 32, 24, 16, 8, 0] ends return_edge 73 Fn.__libc_malloc_impl.t_b70 place___libc_malloc_impl slots 76 77

private theorem b71 : BlockCertificate "__libc_malloc_impl" 71 (Fn.__libc_malloc_impl.instrs_b71 place___libc_malloc_impl) := by
  stack_block [72, 72, 72, 72, 72] ends neutral_edge 4

/-- All generated blocks of `__libc_malloc_impl`, in the order used by its image certificate. -/
theorem checked : Sequence "__libc_malloc_impl" 0 Fn.__libc_malloc_impl.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.cons b19 (.cons b20 (.cons b21 (.cons b22 (.cons b23 (.cons b24 (.cons b25 (.cons b26 (.cons b27 (.cons b28 (.cons b29 (.cons b30 (.cons b31 (.cons b32 (.cons b33 (.cons b34 (.cons b35 (.cons b36 (.cons b37 (.cons b38 (.cons b39 (.cons b40 (.cons b41 (.cons b42 (.cons b43 (.cons b44 (.cons b45 (.cons b46 (.cons b47 (.cons b48 (.cons b49 (.cons b50 (.cons b51 (.cons b52 (.cons b53 (.cons b54 (.cons b55 (.cons b56 (.cons b57 (.cons b58 (.cons b59 (.cons b60 (.cons b61 (.cons b62 (.cons b63 (.cons b64 (.cons b65 (.cons b66 (.cons b67 (.cons b68 (.cons b69 (.cons b70 (.cons b71 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.LibcMallocImpl
