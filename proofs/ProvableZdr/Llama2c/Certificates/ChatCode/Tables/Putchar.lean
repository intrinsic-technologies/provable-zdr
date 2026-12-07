import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.putchar.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Putchar
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "putchar" 0 (Fn.putchar.instrs_b0 place_putchar) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b1 : BlockCertificate "putchar" 1 (Fn.putchar.instrs_b1 place_putchar) := by
  chat_stack_block [0] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "putchar" 2 (Fn.putchar.instrs_b2 place_putchar) := by
  chat_stack_block [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "putchar" 3 (Fn.putchar.instrs_b3 place_putchar) := by
  chat_stack_block [0] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "putchar" 4 (Fn.putchar.instrs_b4 place_putchar) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "putchar" 5 (Fn.putchar.instrs_b5 place_putchar) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "putchar" 6 (Fn.putchar.instrs_b6 place_putchar) := by
  chat_stack_block [0, 0, 0, 0] ends chat_return_edge 4 Fn.putchar.t_b6 place_putchar slots 60

private theorem b7 : BlockCertificate "putchar" 7 (Fn.putchar.instrs_b7 place_putchar) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

/-- All generated blocks of `putchar`, in the order used by its image certificate. -/
theorem checked : Sequence "putchar" 0 Fn.putchar.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.nil))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Putchar
