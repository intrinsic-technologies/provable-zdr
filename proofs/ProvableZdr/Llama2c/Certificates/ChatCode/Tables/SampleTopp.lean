import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.sample_topp.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.SampleTopp
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "sample_topp" 0 (Fn.sample_topp.instrs_b0 place_sample_topp) := by
  chat_stack_block [0, 8, 8, 8, 16, 16, 24, 24, 40, 40, 40, 40, 40] ends chat_neutral_edge 70

private theorem b1 : BlockCertificate "sample_topp" 1 (Fn.sample_topp.instrs_b1 place_sample_topp) := by
  chat_stack_block [40, 40, 40, 40, 40, 40, 40, 40] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "sample_topp" 2 (Fn.sample_topp.instrs_b2 place_sample_topp) := by
  chat_stack_block [40, 40, 40] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "sample_topp" 3 (Fn.sample_topp.instrs_b3 place_sample_topp) := by
  chat_stack_block [40, 40, 40, 40, 40] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "sample_topp" 4 (Fn.sample_topp.instrs_b4 place_sample_topp) := by
  chat_stack_block [40, 40, 40] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "sample_topp" 5 (Fn.sample_topp.instrs_b5 place_sample_topp) := by
  chat_stack_block [40, 40, 40, 40, 40, 40, 40, 40] ends chat_call_edge 4 Fn.sample_topp.t_b5 place_sample_topp slots 67

private theorem b6 : BlockCertificate "sample_topp" 6 (Fn.sample_topp.instrs_b6 place_sample_topp) := by
  chat_stack_block [40, 40, 40] ends chat_neutral_edge 4

private theorem b7 : BlockCertificate "sample_topp" 7 (Fn.sample_topp.instrs_b7 place_sample_topp) := by
  chat_stack_block [40, 40, 40, 40] ends chat_neutral_edge 4

private theorem b8 : BlockCertificate "sample_topp" 8 (Fn.sample_topp.instrs_b8 place_sample_topp) := by
  chat_stack_block [40, 40, 40] ends chat_neutral_edge 4

private theorem b9 : BlockCertificate "sample_topp" 9 (Fn.sample_topp.instrs_b9 place_sample_topp) := by
  chat_stack_block [40, 40, 40] ends chat_neutral_edge 4

private theorem b10 : BlockCertificate "sample_topp" 10 (Fn.sample_topp.instrs_b10 place_sample_topp) := by
  chat_stack_block [40, 40, 40] ends chat_neutral_edge 4

private theorem b11 : BlockCertificate "sample_topp" 11 (Fn.sample_topp.instrs_b11 place_sample_topp) := by
  chat_stack_block [40, 40, 40, 40] ends chat_neutral_edge 4

private theorem b12 : BlockCertificate "sample_topp" 12 (Fn.sample_topp.instrs_b12 place_sample_topp) := by
  chat_stack_block [40, 40, 40, 40] ends chat_neutral_edge 4

private theorem b13 : BlockCertificate "sample_topp" 13 (Fn.sample_topp.instrs_b13 place_sample_topp) := by
  chat_stack_block [40, 40, 40] ends chat_neutral_edge 4

private theorem b14 : BlockCertificate "sample_topp" 14 (Fn.sample_topp.instrs_b14 place_sample_topp) := by
  chat_stack_block [40, 40, 24, 16, 8, 0] ends chat_return_edge 66 Fn.sample_topp.t_b14 place_sample_topp slots 69

private theorem b15 : BlockCertificate "sample_topp" 15 (Fn.sample_topp.instrs_b15 place_sample_topp) := by
  chat_stack_block [40, 40, 40] ends chat_neutral_edge 4

private theorem b16 : BlockCertificate "sample_topp" 16 (Fn.sample_topp.instrs_b16 place_sample_topp) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

private theorem b17 : BlockCertificate "sample_topp" 17 (Fn.sample_topp.instrs_b17 place_sample_topp) := by
  chat_stack_block [40, 40, 24, 16, 8, 0] ends chat_return_edge 66 Fn.sample_topp.t_b17 place_sample_topp slots 69

private theorem b18 : BlockCertificate "sample_topp" 18 (Fn.sample_topp.instrs_b18 place_sample_topp) := by
  chat_stack_block [40, 40, 40, 40, 40] ends chat_call_edge 4 Fn.sample_topp.t_b18 place_sample_topp slots 63

private theorem b19 : BlockCertificate "sample_topp" 19 (Fn.sample_topp.instrs_b19 place_sample_topp) := by
  chat_stack_block [40, 40] ends chat_neutral_edge 4

private theorem b20 : BlockCertificate "sample_topp" 20 (Fn.sample_topp.instrs_b20 place_sample_topp) := by
  chat_stack_block [40, 40, 40] ends chat_neutral_edge 4

/-- All generated blocks of `sample_topp`, in the order used by its image certificate. -/
theorem checked : Sequence "sample_topp" 0 Fn.sample_topp.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.cons b19 (.cons b20 (.nil)))))))))))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.SampleTopp
