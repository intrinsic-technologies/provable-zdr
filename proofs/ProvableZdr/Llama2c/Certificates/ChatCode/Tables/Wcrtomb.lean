import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.wcrtomb.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Wcrtomb
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "wcrtomb" 0 (Fn.wcrtomb.instrs_b0 place_wcrtomb) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b1 : BlockCertificate "wcrtomb" 1 (Fn.wcrtomb.instrs_b1 place_wcrtomb) := by
  chat_stack_block [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "wcrtomb" 2 (Fn.wcrtomb.instrs_b2 place_wcrtomb) := by
  chat_stack_block [0, 8, 8, 8, 8] ends chat_neutral_edge 55

private theorem b3 : BlockCertificate "wcrtomb" 3 (Fn.wcrtomb.instrs_b3 place_wcrtomb) := by
  chat_stack_block [8, 8] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "wcrtomb" 4 (Fn.wcrtomb.instrs_b4 place_wcrtomb) := by
  chat_stack_block [8, 8, 8] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "wcrtomb" 5 (Fn.wcrtomb.instrs_b5 place_wcrtomb) := by
  chat_stack_block [8, 8] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "wcrtomb" 6 (Fn.wcrtomb.instrs_b6 place_wcrtomb) := by
  chat_stack_block [8, 8, 8] ends chat_neutral_edge 4

private theorem b7 : BlockCertificate "wcrtomb" 7 (Fn.wcrtomb.instrs_b7 place_wcrtomb) := by
  chat_stack_block [8] ends chat_call_edge 4 Fn.wcrtomb.t_b7 place_wcrtomb slots 55

private theorem b8 : BlockCertificate "wcrtomb" 8 (Fn.wcrtomb.instrs_b8 place_wcrtomb) := by
  chat_stack_block [8, 8, 8] ends chat_neutral_edge 4

private theorem b9 : BlockCertificate "wcrtomb" 9 (Fn.wcrtomb.instrs_b9 place_wcrtomb) := by
  chat_stack_block [8, 8, 8] ends chat_neutral_edge 4

private theorem b10 : BlockCertificate "wcrtomb" 10 (Fn.wcrtomb.instrs_b10 place_wcrtomb) := by
  chat_stack_block [8, 8] ends chat_neutral_edge 4

private theorem b11 : BlockCertificate "wcrtomb" 11 (Fn.wcrtomb.instrs_b11 place_wcrtomb) := by
  chat_stack_block [8, 0] ends chat_return_edge 55 Fn.wcrtomb.t_b11 place_wcrtomb slots 58

private theorem b12 : BlockCertificate "wcrtomb" 12 (Fn.wcrtomb.instrs_b12 place_wcrtomb) := by
  chat_stack_block [8, 8, 8, 8, 8, 8, 8, 8, 8] ends chat_neutral_edge 4

private theorem b13 : BlockCertificate "wcrtomb" 13 (Fn.wcrtomb.instrs_b13 place_wcrtomb) := by
  chat_stack_block [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] ends chat_neutral_edge 4

private theorem b14 : BlockCertificate "wcrtomb" 14 (Fn.wcrtomb.instrs_b14 place_wcrtomb) := by
  chat_stack_block [8, 8, 8, 8, 8, 8, 8, 8, 8, 8] ends chat_neutral_edge 4

private theorem b15 : BlockCertificate "wcrtomb" 15 (Fn.wcrtomb.instrs_b15 place_wcrtomb) := by
  chat_stack_block [8, 8, 8, 8, 8, 8, 8, 8, 8, 8] ends chat_neutral_edge 4

private theorem b16 : BlockCertificate "wcrtomb" 16 (Fn.wcrtomb.instrs_b16 place_wcrtomb) := by
  chat_stack_block [0] ends chat_neutral_edge 4

private theorem b17 : BlockCertificate "wcrtomb" 17 (Fn.wcrtomb.instrs_b17 place_wcrtomb) := by
  chat_stack_block [0, 0] ends chat_return_edge 4 Fn.wcrtomb.t_b17 place_wcrtomb slots 58

/-- All generated blocks of `wcrtomb`, in the order used by its image certificate. -/
theorem checked : Sequence "wcrtomb" 0 Fn.wcrtomb.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.nil))))))))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Wcrtomb
