import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.fgets.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Fgets
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "fgets" 0 (Fn.fgets.instrs_b0 place_fgets) := by
  chat_stack_block [0, 8, 8, 16, 24, 24, 32, 40, 48, 48, 72, 72, 72] ends chat_neutral_edge 73

private theorem b1 : BlockCertificate "fgets" 1 (Fn.fgets.instrs_b1 place_fgets) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "fgets" 2 (Fn.fgets.instrs_b2 place_fgets) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "fgets" 3 (Fn.fgets.instrs_b3 place_fgets) := by
  chat_stack_block [72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "fgets" 4 (Fn.fgets.instrs_b4 place_fgets) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "fgets" 5 (Fn.fgets.instrs_b5 place_fgets) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "fgets" 6 (Fn.fgets.instrs_b6 place_fgets) := by
  chat_stack_block [72, 72] ends chat_call_edge 4 Fn.fgets.t_b6 place_fgets slots 57

private theorem b7 : BlockCertificate "fgets" 7 (Fn.fgets.instrs_b7 place_fgets) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b8 : BlockCertificate "fgets" 8 (Fn.fgets.instrs_b8 place_fgets) := by
  chat_stack_block [72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b9 : BlockCertificate "fgets" 9 (Fn.fgets.instrs_b9 place_fgets) := by
  chat_stack_block [72, 72] ends chat_call_edge 4 Fn.fgets.t_b9 place_fgets slots 57

private theorem b10 : BlockCertificate "fgets" 10 (Fn.fgets.instrs_b10 place_fgets) := by
  chat_stack_block [72] ends chat_neutral_edge 4

private theorem b11 : BlockCertificate "fgets" 11 (Fn.fgets.instrs_b11 place_fgets) := by
  chat_stack_block [72, 72, 72, 72, 72, 72, 72] ends chat_call_edge 4 Fn.fgets.t_b11 place_fgets slots 68

private theorem b12 : BlockCertificate "fgets" 12 (Fn.fgets.instrs_b12 place_fgets) := by
  chat_stack_block [72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b13 : BlockCertificate "fgets" 13 (Fn.fgets.instrs_b13 place_fgets) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b14 : BlockCertificate "fgets" 14 (Fn.fgets.instrs_b14 place_fgets) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b15 : BlockCertificate "fgets" 15 (Fn.fgets.instrs_b15 place_fgets) := by
  chat_stack_block [72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b16 : BlockCertificate "fgets" 16 (Fn.fgets.instrs_b16 place_fgets) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b17 : BlockCertificate "fgets" 17 (Fn.fgets.instrs_b17 place_fgets) := by
  chat_stack_block [72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b18 : BlockCertificate "fgets" 18 (Fn.fgets.instrs_b18 place_fgets) := by
  chat_stack_block [72, 72, 72] ends chat_call_edge 4 Fn.fgets.t_b18 place_fgets slots 59

private theorem b19 : BlockCertificate "fgets" 19 (Fn.fgets.instrs_b19 place_fgets) := by
  chat_stack_block [72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b20 : BlockCertificate "fgets" 20 (Fn.fgets.instrs_b20 place_fgets) := by
  chat_stack_block [72, 72, 72, 72, 72, 72, 72, 72] ends chat_call_edge 4 Fn.fgets.t_b20 place_fgets slots 70

private theorem b21 : BlockCertificate "fgets" 21 (Fn.fgets.instrs_b21 place_fgets) := by
  chat_stack_block [72] ends chat_neutral_edge 4

private theorem b22 : BlockCertificate "fgets" 22 (Fn.fgets.instrs_b22 place_fgets) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b23 : BlockCertificate "fgets" 23 (Fn.fgets.instrs_b23 place_fgets) := by
  chat_stack_block [72] ends chat_neutral_edge 4

private theorem b24 : BlockCertificate "fgets" 24 (Fn.fgets.instrs_b24 place_fgets) := by
  chat_stack_block [72] ends chat_neutral_edge 4

private theorem b25 : BlockCertificate "fgets" 25 (Fn.fgets.instrs_b25 place_fgets) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b26 : BlockCertificate "fgets" 26 (Fn.fgets.instrs_b26 place_fgets) := by
  chat_stack_block [72, 48, 40, 32, 24, 16, 8, 0] ends chat_return_edge 73 Fn.fgets.t_b26 place_fgets slots 76

private theorem b27 : BlockCertificate "fgets" 27 (Fn.fgets.instrs_b27 place_fgets) := by
  chat_stack_block [72] ends chat_neutral_edge 4

private theorem b28 : BlockCertificate "fgets" 28 (Fn.fgets.instrs_b28 place_fgets) := by
  chat_stack_block [72, 72] ends chat_call_edge 4 Fn.fgets.t_b28 place_fgets slots 57

private theorem b29 : BlockCertificate "fgets" 29 (Fn.fgets.instrs_b29 place_fgets) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b30 : BlockCertificate "fgets" 30 (Fn.fgets.instrs_b30 place_fgets) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b31 : BlockCertificate "fgets" 31 (Fn.fgets.instrs_b31 place_fgets) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b32 : BlockCertificate "fgets" 32 (Fn.fgets.instrs_b32 place_fgets) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b33 : BlockCertificate "fgets" 33 (Fn.fgets.instrs_b33 place_fgets) := by
  chat_stack_block [72] ends chat_neutral_edge 4

private theorem b34 : BlockCertificate "fgets" 34 (Fn.fgets.instrs_b34 place_fgets) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b35 : BlockCertificate "fgets" 35 (Fn.fgets.instrs_b35 place_fgets) := by
  chat_stack_block [72, 72, 72] ends chat_call_edge 4 Fn.fgets.t_b35 place_fgets slots 58

private theorem b36 : BlockCertificate "fgets" 36 (Fn.fgets.instrs_b36 place_fgets) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

/-- All generated blocks of `fgets`, in the order used by its image certificate. -/
theorem checked : Sequence "fgets" 0 Fn.fgets.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.cons b19 (.cons b20 (.cons b21 (.cons b22 (.cons b23 (.cons b24 (.cons b25 (.cons b26 (.cons b27 (.cons b28 (.cons b29 (.cons b30 (.cons b31 (.cons b32 (.cons b33 (.cons b34 (.cons b35 (.cons b36 (.nil)))))))))))))))))))))))))))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Fgets
