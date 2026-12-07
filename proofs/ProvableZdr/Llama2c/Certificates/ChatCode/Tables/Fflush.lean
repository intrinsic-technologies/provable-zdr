import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.fflush.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Fflush
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "fflush" 0 (Fn.fflush.instrs_b0 place_fflush) := by
  chat_stack_block [0, 8, 16, 24, 24] ends chat_neutral_edge 59

private theorem b1 : BlockCertificate "fflush" 1 (Fn.fflush.instrs_b1 place_fflush) := by
  chat_stack_block [24, 24, 24, 24, 24] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "fflush" 2 (Fn.fflush.instrs_b2 place_fflush) := by
  chat_stack_block [24, 24, 24] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "fflush" 3 (Fn.fflush.instrs_b3 place_fflush) := by
  chat_stack_block [24, 24, 24, 24] ends chat_switch_call_edge 4 Fn.fflush.t_b3 place_fflush slots 62

private theorem b4 : BlockCertificate "fflush" 4 (Fn.fflush.instrs_b4 place_fflush) := by
  chat_stack_block [24, 24] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "fflush" 5 (Fn.fflush.instrs_b5 place_fflush) := by
  chat_stack_block [24, 24, 24, 24] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "fflush" 6 (Fn.fflush.instrs_b6 place_fflush) := by
  chat_stack_block [24, 24, 24, 24] ends chat_switch_call_edge 4 Fn.fflush.t_b6 place_fflush slots 62

private theorem b7 : BlockCertificate "fflush" 7 (Fn.fflush.instrs_b7 place_fflush) := by
  chat_stack_block [24, 24, 24, 24, 24, 24] ends chat_neutral_edge 4

private theorem b8 : BlockCertificate "fflush" 8 (Fn.fflush.instrs_b8 place_fflush) := by
  chat_stack_block [24] ends chat_neutral_edge 4

private theorem b9 : BlockCertificate "fflush" 9 (Fn.fflush.instrs_b9 place_fflush) := by
  chat_stack_block [24, 24, 16, 8, 0] ends chat_return_edge 64 Fn.fflush.t_b9 place_fflush slots 67

private theorem b10 : BlockCertificate "fflush" 10 (Fn.fflush.instrs_b10 place_fflush) := by
  chat_stack_block [24, 24, 24, 24] ends chat_neutral_edge 4

private theorem b11 : BlockCertificate "fflush" 11 (Fn.fflush.instrs_b11 place_fflush) := by
  chat_stack_block [24, 24] ends chat_call_edge 4 Fn.fflush.t_b11 place_fflush slots 57

private theorem b12 : BlockCertificate "fflush" 12 (Fn.fflush.instrs_b12 place_fflush) := by
  chat_stack_block [24] ends chat_neutral_edge 4

private theorem b13 : BlockCertificate "fflush" 13 (Fn.fflush.instrs_b13 place_fflush) := by
  chat_stack_block [24, 24, 24] ends chat_neutral_edge 4

private theorem b14 : BlockCertificate "fflush" 14 (Fn.fflush.instrs_b14 place_fflush) := by
  chat_stack_block [24, 24] ends chat_call_edge 4 Fn.fflush.t_b14 place_fflush slots 57

private theorem b15 : BlockCertificate "fflush" 15 (Fn.fflush.instrs_b15 place_fflush) := by
  chat_stack_block [24] ends chat_neutral_edge 4

private theorem b16 : BlockCertificate "fflush" 16 (Fn.fflush.instrs_b16 place_fflush) := by
  chat_stack_block [24] ends chat_call_edge 4 Fn.fflush.t_b16 place_fflush slots 55

private theorem b17 : BlockCertificate "fflush" 17 (Fn.fflush.instrs_b17 place_fflush) := by
  chat_stack_block [24, 24] ends chat_neutral_edge 4

private theorem b18 : BlockCertificate "fflush" 18 (Fn.fflush.instrs_b18 place_fflush) := by
  chat_stack_block [24, 24] ends chat_call_edge 4 Fn.fflush.t_b18 place_fflush slots 57

private theorem b19 : BlockCertificate "fflush" 19 (Fn.fflush.instrs_b19 place_fflush) := by
  chat_stack_block [24, 24, 24, 24] ends chat_neutral_edge 4

private theorem b20 : BlockCertificate "fflush" 20 (Fn.fflush.instrs_b20 place_fflush) := by
  chat_stack_block [24, 24] ends chat_call_edge 4 Fn.fflush.t_b20 place_fflush slots 57

private theorem b21 : BlockCertificate "fflush" 21 (Fn.fflush.instrs_b21 place_fflush) := by
  chat_stack_block [24] ends chat_neutral_edge 4

private theorem b22 : BlockCertificate "fflush" 22 (Fn.fflush.instrs_b22 place_fflush) := by
  chat_stack_block [24, 24] ends chat_neutral_edge 4

private theorem b23 : BlockCertificate "fflush" 23 (Fn.fflush.instrs_b23 place_fflush) := by
  chat_stack_block [24, 24] ends chat_call_edge 4 Fn.fflush.t_b23 place_fflush slots 57

private theorem b24 : BlockCertificate "fflush" 24 (Fn.fflush.instrs_b24 place_fflush) := by
  chat_stack_block [24] ends chat_neutral_edge 4

private theorem b25 : BlockCertificate "fflush" 25 (Fn.fflush.instrs_b25 place_fflush) := by
  chat_stack_block [24, 24] ends chat_neutral_edge 4

private theorem b26 : BlockCertificate "fflush" 26 (Fn.fflush.instrs_b26 place_fflush) := by
  chat_stack_block [24, 24, 24] ends chat_neutral_edge 4

private theorem b27 : BlockCertificate "fflush" 27 (Fn.fflush.instrs_b27 place_fflush) := by
  chat_stack_block [24, 24, 24] ends chat_neutral_edge 4

private theorem b28 : BlockCertificate "fflush" 28 (Fn.fflush.instrs_b28 place_fflush) := by
  chat_stack_block [24, 24] ends chat_call_edge 4 Fn.fflush.t_b28 place_fflush slots 57

private theorem b29 : BlockCertificate "fflush" 29 (Fn.fflush.instrs_b29 place_fflush) := by
  chat_stack_block [24, 24] ends chat_neutral_edge 4

private theorem b30 : BlockCertificate "fflush" 30 (Fn.fflush.instrs_b30 place_fflush) := by
  chat_stack_block [24] ends chat_call_edge 4 Fn.fflush.t_b30 place_fflush slots 55

private theorem b31 : BlockCertificate "fflush" 31 (Fn.fflush.instrs_b31 place_fflush) := by
  chat_stack_block [24] ends chat_neutral_edge 4

private theorem b32 : BlockCertificate "fflush" 32 (Fn.fflush.instrs_b32 place_fflush) := by
  chat_stack_block [24] ends chat_call_edge 4 Fn.fflush.t_b32 place_fflush slots 55

private theorem b33 : BlockCertificate "fflush" 33 (Fn.fflush.instrs_b33 place_fflush) := by
  chat_stack_block [24, 24] ends chat_neutral_edge 4

private theorem b34 : BlockCertificate "fflush" 34 (Fn.fflush.instrs_b34 place_fflush) := by
  chat_stack_block [24, 24] ends chat_neutral_edge 4

private theorem b35 : BlockCertificate "fflush" 35 (Fn.fflush.instrs_b35 place_fflush) := by
  chat_stack_block [24, 24] ends chat_neutral_edge 4

private theorem b36 : BlockCertificate "fflush" 36 (Fn.fflush.instrs_b36 place_fflush) := by
  chat_stack_block [24, 24] ends chat_call_edge 4 Fn.fflush.t_b36 place_fflush slots 57

private theorem b37 : BlockCertificate "fflush" 37 (Fn.fflush.instrs_b37 place_fflush) := by
  chat_stack_block [24] ends chat_neutral_edge 4

private theorem b38 : BlockCertificate "fflush" 38 (Fn.fflush.instrs_b38 place_fflush) := by
  chat_stack_block [24, 24] ends chat_call_edge 4 Fn.fflush.t_b38 place_fflush slots 57

private theorem b39 : BlockCertificate "fflush" 39 (Fn.fflush.instrs_b39 place_fflush) := by
  chat_stack_block [24] ends chat_neutral_edge 4

/-- All generated blocks of `fflush`, in the order used by its image certificate. -/
theorem checked : Sequence "fflush" 0 Fn.fflush.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.cons b19 (.cons b20 (.cons b21 (.cons b22 (.cons b23 (.cons b24 (.cons b25 (.cons b26 (.cons b27 (.cons b28 (.cons b29 (.cons b30 (.cons b31 (.cons b32 (.cons b33 (.cons b34 (.cons b35 (.cons b36 (.cons b37 (.cons b38 (.cons b39 (.nil))))))))))))))))))))))))))))))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Fflush
