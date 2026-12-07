import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.mbrtowc.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Mbrtowc
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "mbrtowc" 0 (Fn.mbrtowc.instrs_b0 place_mbrtowc) := by
  chat_stack_block [0, 24, 24, 24, 24, 24, 24, 24, 24, 24] ends chat_neutral_edge 55

private theorem b1 : BlockCertificate "mbrtowc" 1 (Fn.mbrtowc.instrs_b1 place_mbrtowc) := by
  chat_stack_block [24, 24, 24, 24, 24] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "mbrtowc" 2 (Fn.mbrtowc.instrs_b2 place_mbrtowc) := by
  chat_stack_block [24, 24] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "mbrtowc" 3 (Fn.mbrtowc.instrs_b3 place_mbrtowc) := by
  chat_stack_block [24, 24, 24] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "mbrtowc" 4 (Fn.mbrtowc.instrs_b4 place_mbrtowc) := by
  chat_stack_block [24, 24, 24, 24] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "mbrtowc" 5 (Fn.mbrtowc.instrs_b5 place_mbrtowc) := by
  chat_stack_block [24, 24, 24] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "mbrtowc" 6 (Fn.mbrtowc.instrs_b6 place_mbrtowc) := by
  chat_stack_block [24, 24, 24, 24, 24] ends chat_neutral_edge 4

private theorem b7 : BlockCertificate "mbrtowc" 7 (Fn.mbrtowc.instrs_b7 place_mbrtowc) := by
  chat_stack_block [24] ends chat_neutral_edge 4

private theorem b8 : BlockCertificate "mbrtowc" 8 (Fn.mbrtowc.instrs_b8 place_mbrtowc) := by
  chat_stack_block [24, 24] ends chat_neutral_edge 4

private theorem b9 : BlockCertificate "mbrtowc" 9 (Fn.mbrtowc.instrs_b9 place_mbrtowc) := by
  chat_stack_block [24, 24, 24] ends chat_neutral_edge 4

private theorem b10 : BlockCertificate "mbrtowc" 10 (Fn.mbrtowc.instrs_b10 place_mbrtowc) := by
  chat_stack_block [24, 24] ends chat_call_edge 4 Fn.mbrtowc.t_b10 place_mbrtowc slots 56

private theorem b11 : BlockCertificate "mbrtowc" 11 (Fn.mbrtowc.instrs_b11 place_mbrtowc) := by
  chat_stack_block [24, 24] ends chat_neutral_edge 4

private theorem b12 : BlockCertificate "mbrtowc" 12 (Fn.mbrtowc.instrs_b12 place_mbrtowc) := by
  chat_stack_block [24, 0] ends chat_return_edge 55 Fn.mbrtowc.t_b12 place_mbrtowc slots 58

private theorem b13 : BlockCertificate "mbrtowc" 13 (Fn.mbrtowc.instrs_b13 place_mbrtowc) := by
  chat_stack_block [24, 24, 24, 24, 24] ends chat_neutral_edge 4

private theorem b14 : BlockCertificate "mbrtowc" 14 (Fn.mbrtowc.instrs_b14 place_mbrtowc) := by
  chat_stack_block [24, 24, 24, 24, 24] ends chat_neutral_edge 4

private theorem b15 : BlockCertificate "mbrtowc" 15 (Fn.mbrtowc.instrs_b15 place_mbrtowc) := by
  chat_stack_block [24, 24] ends chat_neutral_edge 4

private theorem b16 : BlockCertificate "mbrtowc" 16 (Fn.mbrtowc.instrs_b16 place_mbrtowc) := by
  chat_stack_block [24] ends chat_neutral_edge 4

private theorem b17 : BlockCertificate "mbrtowc" 17 (Fn.mbrtowc.instrs_b17 place_mbrtowc) := by
  chat_stack_block [24, 24, 24, 24, 24, 24, 24, 24, 24, 24] ends chat_neutral_edge 4

private theorem b18 : BlockCertificate "mbrtowc" 18 (Fn.mbrtowc.instrs_b18 place_mbrtowc) := by
  chat_stack_block [24, 24, 24, 24, 24, 24, 24] ends chat_neutral_edge 4

private theorem b19 : BlockCertificate "mbrtowc" 19 (Fn.mbrtowc.instrs_b19 place_mbrtowc) := by
  chat_stack_block [24, 24] ends chat_neutral_edge 4

private theorem b20 : BlockCertificate "mbrtowc" 20 (Fn.mbrtowc.instrs_b20 place_mbrtowc) := by
  chat_stack_block [24, 24, 24, 24] ends chat_neutral_edge 4

private theorem b21 : BlockCertificate "mbrtowc" 21 (Fn.mbrtowc.instrs_b21 place_mbrtowc) := by
  chat_stack_block [24] ends chat_neutral_edge 4

private theorem b22 : BlockCertificate "mbrtowc" 22 (Fn.mbrtowc.instrs_b22 place_mbrtowc) := by
  chat_stack_block [24, 24, 24, 24] ends chat_neutral_edge 4

/-- All generated blocks of `mbrtowc`, in the order used by its image certificate. -/
theorem checked : Sequence "mbrtowc" 0 Fn.mbrtowc.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.cons b19 (.cons b20 (.cons b21 (.cons b22 (.nil)))))))))))))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Mbrtowc
