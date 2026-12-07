import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.powf.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Powf
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "powf" 0 (Fn.powf.instrs_b0 place_powf) := by
  chat_stack_block [0, 0, 0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b1 : BlockCertificate "powf" 1 (Fn.powf.instrs_b1 place_powf) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "powf" 2 (Fn.powf.instrs_b2 place_powf) := by
  chat_stack_block [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "powf" 3 (Fn.powf.instrs_b3 place_powf) := by
  chat_stack_block [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "powf" 4 (Fn.powf.instrs_b4 place_powf) := by
  chat_stack_block [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "powf" 5 (Fn.powf.instrs_b5 place_powf) := by
  chat_stack_block [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "powf" 6 (Fn.powf.instrs_b6 place_powf) := by
  chat_stack_block [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ends chat_return_edge 4 Fn.powf.t_b6 place_powf slots 87

private theorem b7 : BlockCertificate "powf" 7 (Fn.powf.instrs_b7 place_powf) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b8 : BlockCertificate "powf" 8 (Fn.powf.instrs_b8 place_powf) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b9 : BlockCertificate "powf" 9 (Fn.powf.instrs_b9 place_powf) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b10 : BlockCertificate "powf" 10 (Fn.powf.instrs_b10 place_powf) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b11 : BlockCertificate "powf" 11 (Fn.powf.instrs_b11 place_powf) := by
  chat_stack_block [0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b12 : BlockCertificate "powf" 12 (Fn.powf.instrs_b12 place_powf) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b13 : BlockCertificate "powf" 13 (Fn.powf.instrs_b13 place_powf) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b14 : BlockCertificate "powf" 14 (Fn.powf.instrs_b14 place_powf) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b15 : BlockCertificate "powf" 15 (Fn.powf.instrs_b15 place_powf) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b16 : BlockCertificate "powf" 16 (Fn.powf.instrs_b16 place_powf) := by
  chat_stack_block [0, 0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b17 : BlockCertificate "powf" 17 (Fn.powf.instrs_b17 place_powf) := by
  chat_stack_block [0, 0, 0] ends chat_return_edge 4 Fn.powf.t_b17 place_powf slots 61

private theorem b18 : BlockCertificate "powf" 18 (Fn.powf.instrs_b18 place_powf) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b19 : BlockCertificate "powf" 19 (Fn.powf.instrs_b19 place_powf) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b20 : BlockCertificate "powf" 20 (Fn.powf.instrs_b20 place_powf) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b21 : BlockCertificate "powf" 21 (Fn.powf.instrs_b21 place_powf) := by
  chat_stack_block [0, 0] ends chat_return_edge 4 Fn.powf.t_b21 place_powf slots 59

private theorem b22 : BlockCertificate "powf" 22 (Fn.powf.instrs_b22 place_powf) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b23 : BlockCertificate "powf" 23 (Fn.powf.instrs_b23 place_powf) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b24 : BlockCertificate "powf" 24 (Fn.powf.instrs_b24 place_powf) := by
  chat_stack_block [0] ends chat_return_edge 4 Fn.powf.t_b24 place_powf slots 56

private theorem b25 : BlockCertificate "powf" 25 (Fn.powf.instrs_b25 place_powf) := by
  chat_stack_block [0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b26 : BlockCertificate "powf" 26 (Fn.powf.instrs_b26 place_powf) := by
  chat_stack_block [0, 0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b27 : BlockCertificate "powf" 27 (Fn.powf.instrs_b27 place_powf) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b28 : BlockCertificate "powf" 28 (Fn.powf.instrs_b28 place_powf) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b29 : BlockCertificate "powf" 29 (Fn.powf.instrs_b29 place_powf) := by
  chat_stack_block [0, 0, 0, 0, 0] ends chat_return_edge 4 Fn.powf.t_b29 place_powf slots 64

private theorem b30 : BlockCertificate "powf" 30 (Fn.powf.instrs_b30 place_powf) := by
  chat_stack_block [0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b31 : BlockCertificate "powf" 31 (Fn.powf.instrs_b31 place_powf) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b32 : BlockCertificate "powf" 32 (Fn.powf.instrs_b32 place_powf) := by
  chat_stack_block [0, 0, 0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b33 : BlockCertificate "powf" 33 (Fn.powf.instrs_b33 place_powf) := by
  chat_stack_block [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b34 : BlockCertificate "powf" 34 (Fn.powf.instrs_b34 place_powf) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b35 : BlockCertificate "powf" 35 (Fn.powf.instrs_b35 place_powf) := by
  chat_stack_block [0] ends chat_neutral_edge 4

private theorem b36 : BlockCertificate "powf" 36 (Fn.powf.instrs_b36 place_powf) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b37 : BlockCertificate "powf" 37 (Fn.powf.instrs_b37 place_powf) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b38 : BlockCertificate "powf" 38 (Fn.powf.instrs_b38 place_powf) := by
  chat_stack_block [0] ends chat_neutral_edge 4

private theorem b39 : BlockCertificate "powf" 39 (Fn.powf.instrs_b39 place_powf) := by
  chat_stack_block [0] ends chat_neutral_edge 4

private theorem b40 : BlockCertificate "powf" 40 (Fn.powf.instrs_b40 place_powf) := by
  chat_stack_block [0, 0] ends chat_return_edge 4 Fn.powf.t_b40 place_powf slots 58

/-- All generated blocks of `powf`, in the order used by its image certificate. -/
theorem checked : Sequence "powf" 0 Fn.powf.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.cons b19 (.cons b20 (.cons b21 (.cons b22 (.cons b23 (.cons b24 (.cons b25 (.cons b26 (.cons b27 (.cons b28 (.cons b29 (.cons b30 (.cons b31 (.cons b32 (.cons b33 (.cons b34 (.cons b35 (.cons b36 (.cons b37 (.cons b38 (.cons b39 (.cons b40 (.nil)))))))))))))))))))))))))))))))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Powf
