import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__libc_realloc.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.LibcRealloc
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__libc_realloc" 0 (Fn.__libc_realloc.instrs_b0 place___libc_realloc) := by
  chat_stack_block [0, 8, 16, 24, 32, 32, 40, 48, 72, 72] ends chat_neutral_edge 69

private theorem b1 : BlockCertificate "__libc_realloc" 1 (Fn.__libc_realloc.instrs_b1 place___libc_realloc) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "__libc_realloc" 2 (Fn.__libc_realloc.instrs_b2 place___libc_realloc) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "__libc_realloc" 3 (Fn.__libc_realloc.instrs_b3 place___libc_realloc) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_realloc.instrs_b3 place___libc_realloc).map) live |>.elim

private theorem b4 : BlockCertificate "__libc_realloc" 4 (Fn.__libc_realloc.instrs_b4 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "__libc_realloc" 5 (Fn.__libc_realloc.instrs_b5 place___libc_realloc) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "__libc_realloc" 6 (Fn.__libc_realloc.instrs_b6 place___libc_realloc) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_realloc.instrs_b6 place___libc_realloc).map) live |>.elim

private theorem b7 : BlockCertificate "__libc_realloc" 7 (Fn.__libc_realloc.instrs_b7 place___libc_realloc) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b8 : BlockCertificate "__libc_realloc" 8 (Fn.__libc_realloc.instrs_b8 place___libc_realloc) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_realloc.instrs_b8 place___libc_realloc).map) live |>.elim

private theorem b9 : BlockCertificate "__libc_realloc" 9 (Fn.__libc_realloc.instrs_b9 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b10 : BlockCertificate "__libc_realloc" 10 (Fn.__libc_realloc.instrs_b10 place___libc_realloc) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_realloc.instrs_b10 place___libc_realloc).map) live |>.elim

private theorem b11 : BlockCertificate "__libc_realloc" 11 (Fn.__libc_realloc.instrs_b11 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b12 : BlockCertificate "__libc_realloc" 12 (Fn.__libc_realloc.instrs_b12 place___libc_realloc) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_realloc.instrs_b12 place___libc_realloc).map) live |>.elim

private theorem b13 : BlockCertificate "__libc_realloc" 13 (Fn.__libc_realloc.instrs_b13 place___libc_realloc) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b14 : BlockCertificate "__libc_realloc" 14 (Fn.__libc_realloc.instrs_b14 place___libc_realloc) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_realloc.instrs_b14 place___libc_realloc).map) live |>.elim

private theorem b15 : BlockCertificate "__libc_realloc" 15 (Fn.__libc_realloc.instrs_b15 place___libc_realloc) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b16 : BlockCertificate "__libc_realloc" 16 (Fn.__libc_realloc.instrs_b16 place___libc_realloc) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_realloc.instrs_b16 place___libc_realloc).map) live |>.elim

private theorem b17 : BlockCertificate "__libc_realloc" 17 (Fn.__libc_realloc.instrs_b17 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b18 : BlockCertificate "__libc_realloc" 18 (Fn.__libc_realloc.instrs_b18 place___libc_realloc) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_realloc.instrs_b18 place___libc_realloc).map) live |>.elim

private theorem b19 : BlockCertificate "__libc_realloc" 19 (Fn.__libc_realloc.instrs_b19 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b20 : BlockCertificate "__libc_realloc" 20 (Fn.__libc_realloc.instrs_b20 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b21 : BlockCertificate "__libc_realloc" 21 (Fn.__libc_realloc.instrs_b21 place___libc_realloc) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_realloc.instrs_b21 place___libc_realloc).map) live |>.elim

private theorem b22 : BlockCertificate "__libc_realloc" 22 (Fn.__libc_realloc.instrs_b22 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b23 : BlockCertificate "__libc_realloc" 23 (Fn.__libc_realloc.instrs_b23 place___libc_realloc) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_realloc.instrs_b23 place___libc_realloc).map) live |>.elim

private theorem b24 : BlockCertificate "__libc_realloc" 24 (Fn.__libc_realloc.instrs_b24 place___libc_realloc) := by
  chat_stack_block [72, 48, 48, 40, 32, 24, 16, 8, 0] ends chat_neutral_edge 75

private theorem b25 : BlockCertificate "__libc_realloc" 25 (Fn.__libc_realloc.instrs_b25 place___libc_realloc) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b26 : BlockCertificate "__libc_realloc" 26 (Fn.__libc_realloc.instrs_b26 place___libc_realloc) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_realloc.instrs_b26 place___libc_realloc).map) live |>.elim

private theorem b27 : BlockCertificate "__libc_realloc" 27 (Fn.__libc_realloc.instrs_b27 place___libc_realloc) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b28 : BlockCertificate "__libc_realloc" 28 (Fn.__libc_realloc.instrs_b28 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b29 : BlockCertificate "__libc_realloc" 29 (Fn.__libc_realloc.instrs_b29 place___libc_realloc) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_realloc.instrs_b29 place___libc_realloc).map) live |>.elim

private theorem b30 : BlockCertificate "__libc_realloc" 30 (Fn.__libc_realloc.instrs_b30 place___libc_realloc) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b31 : BlockCertificate "__libc_realloc" 31 (Fn.__libc_realloc.instrs_b31 place___libc_realloc) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b32 : BlockCertificate "__libc_realloc" 32 (Fn.__libc_realloc.instrs_b32 place___libc_realloc) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_realloc.instrs_b32 place___libc_realloc).map) live |>.elim

private theorem b33 : BlockCertificate "__libc_realloc" 33 (Fn.__libc_realloc.instrs_b33 place___libc_realloc) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b34 : BlockCertificate "__libc_realloc" 34 (Fn.__libc_realloc.instrs_b34 place___libc_realloc) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_realloc.instrs_b34 place___libc_realloc).map) live |>.elim

private theorem b35 : BlockCertificate "__libc_realloc" 35 (Fn.__libc_realloc.instrs_b35 place___libc_realloc) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b36 : BlockCertificate "__libc_realloc" 36 (Fn.__libc_realloc.instrs_b36 place___libc_realloc) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_realloc.instrs_b36 place___libc_realloc).map) live |>.elim

private theorem b37 : BlockCertificate "__libc_realloc" 37 (Fn.__libc_realloc.instrs_b37 place___libc_realloc) := by
  chat_stack_block [72] ends chat_call_edge 4 Fn.__libc_realloc.t_b37 place___libc_realloc slots 55

private theorem b38 : BlockCertificate "__libc_realloc" 38 (Fn.__libc_realloc.instrs_b38 place___libc_realloc) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b39 : BlockCertificate "__libc_realloc" 39 (Fn.__libc_realloc.instrs_b39 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b40 : BlockCertificate "__libc_realloc" 40 (Fn.__libc_realloc.instrs_b40 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b41 : BlockCertificate "__libc_realloc" 41 (Fn.__libc_realloc.instrs_b41 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b42 : BlockCertificate "__libc_realloc" 42 (Fn.__libc_realloc.instrs_b42 place___libc_realloc) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b43 : BlockCertificate "__libc_realloc" 43 (Fn.__libc_realloc.instrs_b43 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b44 : BlockCertificate "__libc_realloc" 44 (Fn.__libc_realloc.instrs_b44 place___libc_realloc) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b45 : BlockCertificate "__libc_realloc" 45 (Fn.__libc_realloc.instrs_b45 place___libc_realloc) := by
  chat_stack_block [72, 72] ends chat_call_edge 4 Fn.__libc_realloc.t_b45 place___libc_realloc slots 57

private theorem b46 : BlockCertificate "__libc_realloc" 46 (Fn.__libc_realloc.instrs_b46 place___libc_realloc) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b47 : BlockCertificate "__libc_realloc" 47 (Fn.__libc_realloc.instrs_b47 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72, 72, 72, 72] ends chat_call_edge 4 Fn.__libc_realloc.t_b47 place___libc_realloc slots 68

private theorem b48 : BlockCertificate "__libc_realloc" 48 (Fn.__libc_realloc.instrs_b48 place___libc_realloc) := by
  chat_stack_block [72, 72] ends chat_call_edge 4 Fn.__libc_realloc.t_b48 place___libc_realloc slots 57

private theorem b49 : BlockCertificate "__libc_realloc" 49 (Fn.__libc_realloc.instrs_b49 place___libc_realloc) := by
  chat_stack_block [72, 48, 48, 40, 32, 24, 16, 8, 0] ends chat_return_edge 75 Fn.__libc_realloc.t_b49 place___libc_realloc slots 78

private theorem b50 : BlockCertificate "__libc_realloc" 50 (Fn.__libc_realloc.instrs_b50 place___libc_realloc) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b51 : BlockCertificate "__libc_realloc" 51 (Fn.__libc_realloc.instrs_b51 place___libc_realloc) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b52 : BlockCertificate "__libc_realloc" 52 (Fn.__libc_realloc.instrs_b52 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b53 : BlockCertificate "__libc_realloc" 53 (Fn.__libc_realloc.instrs_b53 place___libc_realloc) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b54 : BlockCertificate "__libc_realloc" 54 (Fn.__libc_realloc.instrs_b54 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b55 : BlockCertificate "__libc_realloc" 55 (Fn.__libc_realloc.instrs_b55 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b56 : BlockCertificate "__libc_realloc" 56 (Fn.__libc_realloc.instrs_b56 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72, 72] ends chat_call_edge 4 Fn.__libc_realloc.t_b56 place___libc_realloc slots 62

private theorem b57 : BlockCertificate "__libc_realloc" 57 (Fn.__libc_realloc.instrs_b57 place___libc_realloc) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b58 : BlockCertificate "__libc_realloc" 58 (Fn.__libc_realloc.instrs_b58 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b59 : BlockCertificate "__libc_realloc" 59 (Fn.__libc_realloc.instrs_b59 place___libc_realloc) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b60 : BlockCertificate "__libc_realloc" 60 (Fn.__libc_realloc.instrs_b60 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b61 : BlockCertificate "__libc_realloc" 61 (Fn.__libc_realloc.instrs_b61 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b62 : BlockCertificate "__libc_realloc" 62 (Fn.__libc_realloc.instrs_b62 place___libc_realloc) := by
  chat_stack_block [72] ends chat_neutral_edge 4

private theorem b63 : BlockCertificate "__libc_realloc" 63 (Fn.__libc_realloc.instrs_b63 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b64 : BlockCertificate "__libc_realloc" 64 (Fn.__libc_realloc.instrs_b64 place___libc_realloc) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_realloc.instrs_b64 place___libc_realloc).map) live |>.elim

private theorem b65 : BlockCertificate "__libc_realloc" 65 (Fn.__libc_realloc.instrs_b65 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b66 : BlockCertificate "__libc_realloc" 66 (Fn.__libc_realloc.instrs_b66 place___libc_realloc) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_realloc.instrs_b66 place___libc_realloc).map) live |>.elim

private theorem b67 : BlockCertificate "__libc_realloc" 67 (Fn.__libc_realloc.instrs_b67 place___libc_realloc) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b68 : BlockCertificate "__libc_realloc" 68 (Fn.__libc_realloc.instrs_b68 place___libc_realloc) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_realloc.instrs_b68 place___libc_realloc).map) live |>.elim

private theorem b69 : BlockCertificate "__libc_realloc" 69 (Fn.__libc_realloc.instrs_b69 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b70 : BlockCertificate "__libc_realloc" 70 (Fn.__libc_realloc.instrs_b70 place___libc_realloc) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b71 : BlockCertificate "__libc_realloc" 71 (Fn.__libc_realloc.instrs_b71 place___libc_realloc) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b72 : BlockCertificate "__libc_realloc" 72 (Fn.__libc_realloc.instrs_b72 place___libc_realloc) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b73 : BlockCertificate "__libc_realloc" 73 (Fn.__libc_realloc.instrs_b73 place___libc_realloc) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.__libc_realloc.instrs_b73 place___libc_realloc).map) live |>.elim

private theorem b74 : BlockCertificate "__libc_realloc" 74 (Fn.__libc_realloc.instrs_b74 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72, 72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b75 : BlockCertificate "__libc_realloc" 75 (Fn.__libc_realloc.instrs_b75 place___libc_realloc) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b76 : BlockCertificate "__libc_realloc" 76 (Fn.__libc_realloc.instrs_b76 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b77 : BlockCertificate "__libc_realloc" 77 (Fn.__libc_realloc.instrs_b77 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b78 : BlockCertificate "__libc_realloc" 78 (Fn.__libc_realloc.instrs_b78 place___libc_realloc) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b79 : BlockCertificate "__libc_realloc" 79 (Fn.__libc_realloc.instrs_b79 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b80 : BlockCertificate "__libc_realloc" 80 (Fn.__libc_realloc.instrs_b80 place___libc_realloc) := by
  chat_stack_block [72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b81 : BlockCertificate "__libc_realloc" 81 (Fn.__libc_realloc.instrs_b81 place___libc_realloc) := by
  chat_stack_block [72] ends chat_neutral_edge 4

/-- All generated blocks of `__libc_realloc`, in the order used by its image certificate. -/
theorem checked : Sequence "__libc_realloc" 0 Fn.__libc_realloc.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.cons b19 (.cons b20 (.cons b21 (.cons b22 (.cons b23 (.cons b24 (.cons b25 (.cons b26 (.cons b27 (.cons b28 (.cons b29 (.cons b30 (.cons b31 (.cons b32 (.cons b33 (.cons b34 (.cons b35 (.cons b36 (.cons b37 (.cons b38 (.cons b39 (.cons b40 (.cons b41 (.cons b42 (.cons b43 (.cons b44 (.cons b45 (.cons b46 (.cons b47 (.cons b48 (.cons b49 (.cons b50 (.cons b51 (.cons b52 (.cons b53 (.cons b54 (.cons b55 (.cons b56 (.cons b57 (.cons b58 (.cons b59 (.cons b60 (.cons b61 (.cons b62 (.cons b63 (.cons b64 (.cons b65 (.cons b66 (.cons b67 (.cons b68 (.cons b69 (.cons b70 (.cons b71 (.cons b72 (.cons b73 (.cons b74 (.cons b75 (.cons b76 (.cons b77 (.cons b78 (.cons b79 (.cons b80 (.cons b81 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.LibcRealloc
