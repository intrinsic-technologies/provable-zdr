import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.arg_n.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.ArgN
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "arg_n" 0 (Fn.arg_n.instrs_b0 place_arg_n) := by
  chat_stack_block [0, 0, 0, 0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b1 : BlockCertificate "arg_n" 1 (Fn.arg_n.instrs_b1 place_arg_n) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "arg_n" 2 (Fn.arg_n.instrs_b2 place_arg_n) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "arg_n" 3 (Fn.arg_n.instrs_b3 place_arg_n) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "arg_n" 4 (Fn.arg_n.instrs_b4 place_arg_n) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "arg_n" 5 (Fn.arg_n.instrs_b5 place_arg_n) := by
  chat_stack_block [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "arg_n" 6 (Fn.arg_n.instrs_b6 place_arg_n) := by
  chat_stack_block [0] ends chat_neutral_edge 4

private theorem b7 : BlockCertificate "arg_n" 7 (Fn.arg_n.instrs_b7 place_arg_n) := by
  chat_stack_block [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b8 : BlockCertificate "arg_n" 8 (Fn.arg_n.instrs_b8 place_arg_n) := by
  chat_stack_block [0] ends chat_neutral_edge 4

private theorem b9 : BlockCertificate "arg_n" 9 (Fn.arg_n.instrs_b9 place_arg_n) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b10 : BlockCertificate "arg_n" 10 (Fn.arg_n.instrs_b10 place_arg_n) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b11 : BlockCertificate "arg_n" 11 (Fn.arg_n.instrs_b11 place_arg_n) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b12 : BlockCertificate "arg_n" 12 (Fn.arg_n.instrs_b12 place_arg_n) := by
  chat_stack_block [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b13 : BlockCertificate "arg_n" 13 (Fn.arg_n.instrs_b13 place_arg_n) := by
  chat_stack_block [0, 0] ends chat_return_edge 4 Fn.arg_n.t_b13 place_arg_n slots 58

private theorem b14 : BlockCertificate "arg_n" 14 (Fn.arg_n.instrs_b14 place_arg_n) := by
  chat_stack_block [0, 0, 0, 0] ends chat_neutral_edge 4

/-- All generated blocks of `arg_n`, in the order used by its image certificate. -/
theorem checked : Sequence "arg_n" 0 Fn.arg_n.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.nil)))))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.ArgN
