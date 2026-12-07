import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.sincosf.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Sincosf
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "sincosf" 0 (Fn.sincosf.instrs_b0 place_sincosf) := by
  chat_stack_block [0, 8, 8, 16, 16, 24, 24, 24, 32, 32, 72, 72] ends chat_neutral_edge 73

private theorem b1 : BlockCertificate "sincosf" 1 (Fn.sincosf.instrs_b1 place_sincosf) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "sincosf" 2 (Fn.sincosf.instrs_b2 place_sincosf) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "sincosf" 3 (Fn.sincosf.instrs_b3 place_sincosf) := by
  chat_stack_block [72] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "sincosf" 4 (Fn.sincosf.instrs_b4 place_sincosf) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "sincosf" 5 (Fn.sincosf.instrs_b5 place_sincosf) := by
  chat_stack_block [72, 32, 24, 16, 8, 0] ends chat_return_edge 67 Fn.sincosf.t_b5 place_sincosf slots 70

private theorem b6 : BlockCertificate "sincosf" 6 (Fn.sincosf.instrs_b6 place_sincosf) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b7 : BlockCertificate "sincosf" 7 (Fn.sincosf.instrs_b7 place_sincosf) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b8 : BlockCertificate "sincosf" 8 (Fn.sincosf.instrs_b8 place_sincosf) := by
  chat_stack_block [72, 72, 72] ends chat_call_edge 4 Fn.sincosf.t_b8 place_sincosf slots 58

private theorem b9 : BlockCertificate "sincosf" 9 (Fn.sincosf.instrs_b9 place_sincosf) := by
  chat_stack_block [72, 72, 72, 72] ends chat_call_edge 4 Fn.sincosf.t_b9 place_sincosf slots 60

private theorem b10 : BlockCertificate "sincosf" 10 (Fn.sincosf.instrs_b10 place_sincosf) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b11 : BlockCertificate "sincosf" 11 (Fn.sincosf.instrs_b11 place_sincosf) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b12 : BlockCertificate "sincosf" 12 (Fn.sincosf.instrs_b12 place_sincosf) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b13 : BlockCertificate "sincosf" 13 (Fn.sincosf.instrs_b13 place_sincosf) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b14 : BlockCertificate "sincosf" 14 (Fn.sincosf.instrs_b14 place_sincosf) := by
  chat_stack_block [72, 72, 72, 72, 72] ends chat_call_edge 4 Fn.sincosf.t_b14 place_sincosf slots 63

private theorem b15 : BlockCertificate "sincosf" 15 (Fn.sincosf.instrs_b15 place_sincosf) := by
  chat_stack_block [72] ends chat_neutral_edge 4

private theorem b16 : BlockCertificate "sincosf" 16 (Fn.sincosf.instrs_b16 place_sincosf) := by
  chat_stack_block [72, 72, 72, 72] ends chat_call_edge 4 Fn.sincosf.t_b16 place_sincosf slots 60

private theorem b17 : BlockCertificate "sincosf" 17 (Fn.sincosf.instrs_b17 place_sincosf) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b18 : BlockCertificate "sincosf" 18 (Fn.sincosf.instrs_b18 place_sincosf) := by
  chat_stack_block [72, 72, 72, 72, 72] ends chat_call_edge 4 Fn.sincosf.t_b18 place_sincosf slots 63

private theorem b19 : BlockCertificate "sincosf" 19 (Fn.sincosf.instrs_b19 place_sincosf) := by
  chat_stack_block [72] ends chat_neutral_edge 4

private theorem b20 : BlockCertificate "sincosf" 20 (Fn.sincosf.instrs_b20 place_sincosf) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b21 : BlockCertificate "sincosf" 21 (Fn.sincosf.instrs_b21 place_sincosf) := by
  chat_stack_block [72] ends chat_neutral_edge 4

private theorem b22 : BlockCertificate "sincosf" 22 (Fn.sincosf.instrs_b22 place_sincosf) := by
  chat_stack_block [72, 72, 72] ends chat_call_edge 4 Fn.sincosf.t_b22 place_sincosf slots 58

private theorem b23 : BlockCertificate "sincosf" 23 (Fn.sincosf.instrs_b23 place_sincosf) := by
  chat_stack_block [72, 72, 72, 72, 72, 72] ends chat_call_edge 4 Fn.sincosf.t_b23 place_sincosf slots 64

private theorem b24 : BlockCertificate "sincosf" 24 (Fn.sincosf.instrs_b24 place_sincosf) := by
  chat_stack_block [72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b25 : BlockCertificate "sincosf" 25 (Fn.sincosf.instrs_b25 place_sincosf) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b26 : BlockCertificate "sincosf" 26 (Fn.sincosf.instrs_b26 place_sincosf) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b27 : BlockCertificate "sincosf" 27 (Fn.sincosf.instrs_b27 place_sincosf) := by
  chat_stack_block [72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b28 : BlockCertificate "sincosf" 28 (Fn.sincosf.instrs_b28 place_sincosf) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b29 : BlockCertificate "sincosf" 29 (Fn.sincosf.instrs_b29 place_sincosf) := by
  chat_stack_block [72, 72, 72, 72] ends chat_call_edge 4 Fn.sincosf.t_b29 place_sincosf slots 61

private theorem b30 : BlockCertificate "sincosf" 30 (Fn.sincosf.instrs_b30 place_sincosf) := by
  chat_stack_block [72, 72, 72, 72] ends chat_call_edge 4 Fn.sincosf.t_b30 place_sincosf slots 60

private theorem b31 : BlockCertificate "sincosf" 31 (Fn.sincosf.instrs_b31 place_sincosf) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b32 : BlockCertificate "sincosf" 32 (Fn.sincosf.instrs_b32 place_sincosf) := by
  chat_stack_block [72, 72, 72, 72] ends chat_call_edge 4 Fn.sincosf.t_b32 place_sincosf slots 61

private theorem b33 : BlockCertificate "sincosf" 33 (Fn.sincosf.instrs_b33 place_sincosf) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b34 : BlockCertificate "sincosf" 34 (Fn.sincosf.instrs_b34 place_sincosf) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b35 : BlockCertificate "sincosf" 35 (Fn.sincosf.instrs_b35 place_sincosf) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b36 : BlockCertificate "sincosf" 36 (Fn.sincosf.instrs_b36 place_sincosf) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b37 : BlockCertificate "sincosf" 37 (Fn.sincosf.instrs_b37 place_sincosf) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b38 : BlockCertificate "sincosf" 38 (Fn.sincosf.instrs_b38 place_sincosf) := by
  chat_stack_block [72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b39 : BlockCertificate "sincosf" 39 (Fn.sincosf.instrs_b39 place_sincosf) := by
  chat_stack_block [72, 72] ends chat_call_edge 4 Fn.sincosf.t_b39 place_sincosf slots 57

private theorem b40 : BlockCertificate "sincosf" 40 (Fn.sincosf.instrs_b40 place_sincosf) := by
  chat_stack_block [72, 72, 72] ends chat_call_edge 4 Fn.sincosf.t_b40 place_sincosf slots 59

private theorem b41 : BlockCertificate "sincosf" 41 (Fn.sincosf.instrs_b41 place_sincosf) := by
  chat_stack_block [72, 72, 72] ends chat_call_edge 4 Fn.sincosf.t_b41 place_sincosf slots 59

private theorem b42 : BlockCertificate "sincosf" 42 (Fn.sincosf.instrs_b42 place_sincosf) := by
  chat_stack_block [72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b43 : BlockCertificate "sincosf" 43 (Fn.sincosf.instrs_b43 place_sincosf) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b44 : BlockCertificate "sincosf" 44 (Fn.sincosf.instrs_b44 place_sincosf) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b45 : BlockCertificate "sincosf" 45 (Fn.sincosf.instrs_b45 place_sincosf) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b46 : BlockCertificate "sincosf" 46 (Fn.sincosf.instrs_b46 place_sincosf) := by
  chat_stack_block [72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b47 : BlockCertificate "sincosf" 47 (Fn.sincosf.instrs_b47 place_sincosf) := by
  chat_stack_block [72, 72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b48 : BlockCertificate "sincosf" 48 (Fn.sincosf.instrs_b48 place_sincosf) := by
  chat_stack_block [72, 72, 72, 72] ends chat_neutral_edge 4

/-- All generated blocks of `sincosf`, in the order used by its image certificate. -/
theorem checked : Sequence "sincosf" 0 Fn.sincosf.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.cons b19 (.cons b20 (.cons b21 (.cons b22 (.cons b23 (.cons b24 (.cons b25 (.cons b26 (.cons b27 (.cons b28 (.cons b29 (.cons b30 (.cons b31 (.cons b32 (.cons b33 (.cons b34 (.cons b35 (.cons b36 (.cons b37 (.cons b38 (.cons b39 (.cons b40 (.cons b41 (.cons b42 (.cons b43 (.cons b44 (.cons b45 (.cons b46 (.cons b47 (.cons b48 (.nil)))))))))))))))))))))))))))))))))))))))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Sincosf
