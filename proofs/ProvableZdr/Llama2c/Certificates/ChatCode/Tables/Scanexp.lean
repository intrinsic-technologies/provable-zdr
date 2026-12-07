import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.scanexp.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Scanexp
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "scanexp" 0 (Fn.scanexp.instrs_b0 place_scanexp) := by
  chat_stack_block [0, 8, 16, 16, 24, 32, 32, 40, 40, 40] ends chat_neutral_edge 67

private theorem b1 : BlockCertificate "scanexp" 1 (Fn.scanexp.instrs_b1 place_scanexp) := by
  chat_stack_block [40, 40, 40] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "scanexp" 2 (Fn.scanexp.instrs_b2 place_scanexp) := by
  chat_stack_block [40, 40, 40] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "scanexp" 3 (Fn.scanexp.instrs_b3 place_scanexp) := by
  chat_stack_block [40, 40, 40] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "scanexp" 4 (Fn.scanexp.instrs_b4 place_scanexp) := by
  chat_stack_block [40, 40, 40] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "scanexp" 5 (Fn.scanexp.instrs_b5 place_scanexp) := by
  chat_stack_block [40, 40, 40] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "scanexp" 6 (Fn.scanexp.instrs_b6 place_scanexp) := by
  chat_stack_block [40, 40, 40, 40, 40] ends chat_neutral_edge 4

private theorem b7 : BlockCertificate "scanexp" 7 (Fn.scanexp.instrs_b7 place_scanexp) := by
  chat_stack_block [40] ends chat_call_edge 4 Fn.scanexp.t_b7 place_scanexp slots 55

private theorem b8 : BlockCertificate "scanexp" 8 (Fn.scanexp.instrs_b8 place_scanexp) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

private theorem b9 : BlockCertificate "scanexp" 9 (Fn.scanexp.instrs_b9 place_scanexp) := by
  chat_stack_block [40, 40] ends chat_call_edge 4 Fn.scanexp.t_b9 place_scanexp slots 57

private theorem b10 : BlockCertificate "scanexp" 10 (Fn.scanexp.instrs_b10 place_scanexp) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

private theorem b11 : BlockCertificate "scanexp" 11 (Fn.scanexp.instrs_b11 place_scanexp) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

private theorem b12 : BlockCertificate "scanexp" 12 (Fn.scanexp.instrs_b12 place_scanexp) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

private theorem b13 : BlockCertificate "scanexp" 13 (Fn.scanexp.instrs_b13 place_scanexp) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

private theorem b14 : BlockCertificate "scanexp" 14 (Fn.scanexp.instrs_b14 place_scanexp) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

private theorem b15 : BlockCertificate "scanexp" 15 (Fn.scanexp.instrs_b15 place_scanexp) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

private theorem b16 : BlockCertificate "scanexp" 16 (Fn.scanexp.instrs_b16 place_scanexp) := by
  chat_stack_block [40, 40, 40] ends chat_neutral_edge 4

private theorem b17 : BlockCertificate "scanexp" 17 (Fn.scanexp.instrs_b17 place_scanexp) := by
  chat_stack_block [40] ends chat_neutral_edge 4

private theorem b18 : BlockCertificate "scanexp" 18 (Fn.scanexp.instrs_b18 place_scanexp) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

private theorem b19 : BlockCertificate "scanexp" 19 (Fn.scanexp.instrs_b19 place_scanexp) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

private theorem b20 : BlockCertificate "scanexp" 20 (Fn.scanexp.instrs_b20 place_scanexp) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

private theorem b21 : BlockCertificate "scanexp" 21 (Fn.scanexp.instrs_b21 place_scanexp) := by
  chat_stack_block [40, 40] ends chat_call_edge 4 Fn.scanexp.t_b21 place_scanexp slots 57

private theorem b22 : BlockCertificate "scanexp" 22 (Fn.scanexp.instrs_b22 place_scanexp) := by
  chat_stack_block [40] ends chat_neutral_edge 4

private theorem b23 : BlockCertificate "scanexp" 23 (Fn.scanexp.instrs_b23 place_scanexp) := by
  chat_stack_block [40] ends chat_neutral_edge 4

private theorem b24 : BlockCertificate "scanexp" 24 (Fn.scanexp.instrs_b24 place_scanexp) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

private theorem b25 : BlockCertificate "scanexp" 25 (Fn.scanexp.instrs_b25 place_scanexp) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

private theorem b26 : BlockCertificate "scanexp" 26 (Fn.scanexp.instrs_b26 place_scanexp) := by
  chat_stack_block [40, 40, 40, 40, 40] ends chat_neutral_edge 4

private theorem b27 : BlockCertificate "scanexp" 27 (Fn.scanexp.instrs_b27 place_scanexp) := by
  chat_stack_block [40, 40, 40, 40] ends chat_neutral_edge 4

private theorem b28 : BlockCertificate "scanexp" 28 (Fn.scanexp.instrs_b28 place_scanexp) := by
  chat_stack_block [40, 40, 40] ends chat_neutral_edge 4

private theorem b29 : BlockCertificate "scanexp" 29 (Fn.scanexp.instrs_b29 place_scanexp) := by
  chat_stack_block [40, 40] ends chat_call_edge 4 Fn.scanexp.t_b29 place_scanexp slots 57

private theorem b30 : BlockCertificate "scanexp" 30 (Fn.scanexp.instrs_b30 place_scanexp) := by
  chat_stack_block [40] ends chat_neutral_edge 4

private theorem b31 : BlockCertificate "scanexp" 31 (Fn.scanexp.instrs_b31 place_scanexp) := by
  chat_stack_block [40] ends chat_neutral_edge 4

private theorem b32 : BlockCertificate "scanexp" 32 (Fn.scanexp.instrs_b32 place_scanexp) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

private theorem b33 : BlockCertificate "scanexp" 33 (Fn.scanexp.instrs_b33 place_scanexp) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

private theorem b34 : BlockCertificate "scanexp" 34 (Fn.scanexp.instrs_b34 place_scanexp) := by
  chat_stack_block [40, 40, 40, 40, 40] ends chat_neutral_edge 4

private theorem b35 : BlockCertificate "scanexp" 35 (Fn.scanexp.instrs_b35 place_scanexp) := by
  chat_stack_block [40, 40, 40, 40] ends chat_neutral_edge 4

private theorem b36 : BlockCertificate "scanexp" 36 (Fn.scanexp.instrs_b36 place_scanexp) := by
  chat_stack_block [40, 40] ends chat_call_edge 4 Fn.scanexp.t_b36 place_scanexp slots 57

private theorem b37 : BlockCertificate "scanexp" 37 (Fn.scanexp.instrs_b37 place_scanexp) := by
  chat_stack_block [40] ends chat_neutral_edge 4

private theorem b38 : BlockCertificate "scanexp" 38 (Fn.scanexp.instrs_b38 place_scanexp) := by
  chat_stack_block [40] ends chat_neutral_edge 4

private theorem b39 : BlockCertificate "scanexp" 39 (Fn.scanexp.instrs_b39 place_scanexp) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

private theorem b40 : BlockCertificate "scanexp" 40 (Fn.scanexp.instrs_b40 place_scanexp) := by
  chat_stack_block [40, 40, 40] ends chat_neutral_edge 4

private theorem b41 : BlockCertificate "scanexp" 41 (Fn.scanexp.instrs_b41 place_scanexp) := by
  chat_stack_block [40, 40, 40, 40] ends chat_neutral_edge 4

private theorem b42 : BlockCertificate "scanexp" 42 (Fn.scanexp.instrs_b42 place_scanexp) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

private theorem b43 : BlockCertificate "scanexp" 43 (Fn.scanexp.instrs_b43 place_scanexp) := by
  chat_stack_block [40] ends chat_neutral_edge 4

private theorem b44 : BlockCertificate "scanexp" 44 (Fn.scanexp.instrs_b44 place_scanexp) := by
  chat_stack_block [40, 40, 40, 40] ends chat_neutral_edge 4

private theorem b45 : BlockCertificate "scanexp" 45 (Fn.scanexp.instrs_b45 place_scanexp) := by
  chat_stack_block [40, 32, 32, 24, 16, 8, 0] ends chat_return_edge 70 Fn.scanexp.t_b45 place_scanexp slots 73

/-- All generated blocks of `scanexp`, in the order used by its image certificate. -/
theorem checked : Sequence "scanexp" 0 Fn.scanexp.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.cons b19 (.cons b20 (.cons b21 (.cons b22 (.cons b23 (.cons b24 (.cons b25 (.cons b26 (.cons b27 (.cons b28 (.cons b29 (.cons b30 (.cons b31 (.cons b32 (.cons b33 (.cons b34 (.cons b35 (.cons b36 (.cons b37 (.cons b38 (.cons b39 (.cons b40 (.cons b41 (.cons b42 (.cons b43 (.cons b44 (.cons b45 (.nil))))))))))))))))))))))))))))))))))))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Scanexp
