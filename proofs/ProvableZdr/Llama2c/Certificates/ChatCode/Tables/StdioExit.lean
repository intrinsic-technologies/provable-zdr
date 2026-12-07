import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__stdio_exit.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.StdioExit
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__stdio_exit" 0 (Fn.__stdio_exit.instrs_b0 place___stdio_exit) := by
  chat_stack_block [0, 8] ends chat_call_edge 55 Fn.__stdio_exit.t_b0 place___stdio_exit slots 57

private theorem b1 : BlockCertificate "__stdio_exit" 1 (Fn.__stdio_exit.instrs_b1 place___stdio_exit) := by
  chat_stack_block [8, 8] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "__stdio_exit" 2 (Fn.__stdio_exit.instrs_b2 place___stdio_exit) := by
  chat_stack_block [8, 8] ends chat_call_edge 4 Fn.__stdio_exit.t_b2 place___stdio_exit slots 57

private theorem b3 : BlockCertificate "__stdio_exit" 3 (Fn.__stdio_exit.instrs_b3 place___stdio_exit) := by
  chat_stack_block [8] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "__stdio_exit" 4 (Fn.__stdio_exit.instrs_b4 place___stdio_exit) := by
  chat_stack_block [8, 8] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "__stdio_exit" 5 (Fn.__stdio_exit.instrs_b5 place___stdio_exit) := by
  chat_stack_block [8, 8] ends chat_call_edge 4 Fn.__stdio_exit.t_b5 place___stdio_exit slots 57

private theorem b6 : BlockCertificate "__stdio_exit" 6 (Fn.__stdio_exit.instrs_b6 place___stdio_exit) := by
  chat_stack_block [8, 8] ends chat_call_edge 4 Fn.__stdio_exit.t_b6 place___stdio_exit slots 57

private theorem b7 : BlockCertificate "__stdio_exit" 7 (Fn.__stdio_exit.instrs_b7 place___stdio_exit) := by
  chat_stack_block [8, 8, 0] ends chat_neutral_edge 58

/-- All generated blocks of `__stdio_exit`, in the order used by its image certificate. -/
theorem checked : Sequence "__stdio_exit" 0 Fn.__stdio_exit.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.nil))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.StdioExit
