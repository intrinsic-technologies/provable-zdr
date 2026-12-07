import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.matmul.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Matmul
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "matmul" 0 (Fn.matmul.instrs_b0 place_matmul) := by
  chat_stack_block [0, 8, 8, 16, 24, 32, 40, 48, 48, 48, 48] ends chat_neutral_edge 67

private theorem b1 : BlockCertificate "matmul" 1 (Fn.matmul.instrs_b1 place_matmul) := by
  chat_stack_block [48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "matmul" 2 (Fn.matmul.instrs_b2 place_matmul) := by
  chat_stack_block [48, 48] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "matmul" 3 (Fn.matmul.instrs_b3 place_matmul) := by
  chat_stack_block [48, 48, 48, 48, 48] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "matmul" 4 (Fn.matmul.instrs_b4 place_matmul) := by
  chat_stack_block [48, 40, 32, 24, 16, 8, 0] ends chat_return_edge 71 Fn.matmul.t_b4 place_matmul slots 74

private theorem b5 : BlockCertificate "matmul" 5 (Fn.matmul.instrs_b5 place_matmul) := by
  chat_stack_block [48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "matmul" 6 (Fn.matmul.instrs_b6 place_matmul) := by
  chat_stack_block [48, 48, 48, 48, 48, 48, 48] ends chat_neutral_edge 4

private theorem b7 : BlockCertificate "matmul" 7 (Fn.matmul.instrs_b7 place_matmul) := by
  chat_stack_block [48, 48, 48, 48, 48] ends chat_neutral_edge 4

private theorem b8 : BlockCertificate "matmul" 8 (Fn.matmul.instrs_b8 place_matmul) := by
  chat_stack_block [48, 48, 48, 48, 48, 48] ends chat_neutral_edge 4

private theorem b9 : BlockCertificate "matmul" 9 (Fn.matmul.instrs_b9 place_matmul) := by
  chat_stack_block [48, 48, 48, 48, 48] ends chat_neutral_edge 4

private theorem b10 : BlockCertificate "matmul" 10 (Fn.matmul.instrs_b10 place_matmul) := by
  chat_stack_block [48, 48, 48, 48, 48, 48, 48, 48, 48, 48] ends chat_neutral_edge 4

private theorem b11 : BlockCertificate "matmul" 11 (Fn.matmul.instrs_b11 place_matmul) := by
  chat_stack_block [48, 48, 48, 48, 48, 48, 48, 48, 48, 48] ends chat_neutral_edge 4

private theorem b12 : BlockCertificate "matmul" 12 (Fn.matmul.instrs_b12 place_matmul) := by
  chat_stack_block [48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48] ends chat_neutral_edge 4

private theorem b13 : BlockCertificate "matmul" 13 (Fn.matmul.instrs_b13 place_matmul) := by
  chat_stack_block [48, 48, 48, 48, 48] ends chat_neutral_edge 4

private theorem b14 : BlockCertificate "matmul" 14 (Fn.matmul.instrs_b14 place_matmul) := by
  chat_stack_block [48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48] ends chat_neutral_edge 4

private theorem b15 : BlockCertificate "matmul" 15 (Fn.matmul.instrs_b15 place_matmul) := by
  chat_stack_block [48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48] ends chat_neutral_edge 4

private theorem b16 : BlockCertificate "matmul" 16 (Fn.matmul.instrs_b16 place_matmul) := by
  chat_stack_block [48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48] ends chat_neutral_edge 4

private theorem b17 : BlockCertificate "matmul" 17 (Fn.matmul.instrs_b17 place_matmul) := by
  chat_stack_block [48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48] ends chat_neutral_edge 4

private theorem b18 : BlockCertificate "matmul" 18 (Fn.matmul.instrs_b18 place_matmul) := by
  chat_stack_block [48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48] ends chat_neutral_edge 4

private theorem b19 : BlockCertificate "matmul" 19 (Fn.matmul.instrs_b19 place_matmul) := by
  chat_stack_block [48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48] ends chat_neutral_edge 4

private theorem b20 : BlockCertificate "matmul" 20 (Fn.matmul.instrs_b20 place_matmul) := by
  chat_stack_block [48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48] ends chat_neutral_edge 4

private theorem b21 : BlockCertificate "matmul" 21 (Fn.matmul.instrs_b21 place_matmul) := by
  chat_stack_block [48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48] ends chat_neutral_edge 4

private theorem b22 : BlockCertificate "matmul" 22 (Fn.matmul.instrs_b22 place_matmul) := by
  chat_stack_block [48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48] ends chat_neutral_edge 4

private theorem b23 : BlockCertificate "matmul" 23 (Fn.matmul.instrs_b23 place_matmul) := by
  chat_stack_block [48, 48, 48, 48, 48, 48, 48, 48] ends chat_neutral_edge 4

private theorem b24 : BlockCertificate "matmul" 24 (Fn.matmul.instrs_b24 place_matmul) := by
  chat_stack_block [48, 48] ends chat_neutral_edge 4

private theorem b25 : BlockCertificate "matmul" 25 (Fn.matmul.instrs_b25 place_matmul) := by
  chat_stack_block [48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48] ends chat_neutral_edge 4

private theorem b26 : BlockCertificate "matmul" 26 (Fn.matmul.instrs_b26 place_matmul) := by
  chat_stack_block [48, 48, 48, 48, 48, 48, 48, 48] ends chat_neutral_edge 4

private theorem b27 : BlockCertificate "matmul" 27 (Fn.matmul.instrs_b27 place_matmul) := by
  chat_stack_block [48, 40, 32, 24, 16, 8, 0] ends chat_return_edge 71 Fn.matmul.t_b27 place_matmul slots 74

private theorem b28 : BlockCertificate "matmul" 28 (Fn.matmul.instrs_b28 place_matmul) := by
  chat_stack_block [48, 48, 48, 48, 48] ends chat_neutral_edge 4

/-- All generated blocks of `matmul`, in the order used by its image certificate. -/
theorem checked : Sequence "matmul" 0 Fn.matmul.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.cons b19 (.cons b20 (.cons b21 (.cons b22 (.cons b23 (.cons b24 (.cons b25 (.cons b26 (.cons b27 (.cons b28 (.nil)))))))))))))))))))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Matmul
