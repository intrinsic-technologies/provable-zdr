import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.sample_part_0.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.SamplePart0
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "sample.part.0" 0 (Fn.sample_part_0.instrs_b0 place_sample_part_0) := by
  chat_stack_block [0, 8, 16, 16, 24, 32, 32, 40, 48, 72, 72, 72] ends chat_neutral_edge 71

private theorem b1 : BlockCertificate "sample.part.0" 1 (Fn.sample_part_0.instrs_b1 place_sample_part_0) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "sample.part.0" 2 (Fn.sample_part_0.instrs_b2 place_sample_part_0) := by
  chat_stack_block [72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "sample.part.0" 3 (Fn.sample_part_0.instrs_b3 place_sample_part_0) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "sample.part.0" 4 (Fn.sample_part_0.instrs_b4 place_sample_part_0) := by
  chat_stack_block [72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "sample.part.0" 5 (Fn.sample_part_0.instrs_b5 place_sample_part_0) := by
  chat_stack_block [72, 72, 72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "sample.part.0" 6 (Fn.sample_part_0.instrs_b6 place_sample_part_0) := by
  chat_stack_block [72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b7 : BlockCertificate "sample.part.0" 7 (Fn.sample_part_0.instrs_b7 place_sample_part_0) := by
  chat_stack_block [72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b8 : BlockCertificate "sample.part.0" 8 (Fn.sample_part_0.instrs_b8 place_sample_part_0) := by
  chat_stack_block [72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b9 : BlockCertificate "sample.part.0" 9 (Fn.sample_part_0.instrs_b9 place_sample_part_0) := by
  chat_stack_block [72, 72, 72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b10 : BlockCertificate "sample.part.0" 10 (Fn.sample_part_0.instrs_b10 place_sample_part_0) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b11 : BlockCertificate "sample.part.0" 11 (Fn.sample_part_0.instrs_b11 place_sample_part_0) := by
  chat_stack_block [72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b12 : BlockCertificate "sample.part.0" 12 (Fn.sample_part_0.instrs_b12 place_sample_part_0) := by
  chat_stack_block [72] ends chat_neutral_edge 4

private theorem b13 : BlockCertificate "sample.part.0" 13 (Fn.sample_part_0.instrs_b13 place_sample_part_0) := by
  chat_stack_block [72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b14 : BlockCertificate "sample.part.0" 14 (Fn.sample_part_0.instrs_b14 place_sample_part_0) := by
  chat_stack_block [72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b15 : BlockCertificate "sample.part.0" 15 (Fn.sample_part_0.instrs_b15 place_sample_part_0) := by
  chat_stack_block [72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b16 : BlockCertificate "sample.part.0" 16 (Fn.sample_part_0.instrs_b16 place_sample_part_0) := by
  chat_stack_block [72, 72, 72, 72, 72, 72] ends chat_call_edge 4 Fn.sample_part_0.t_b16 place_sample_part_0 slots 64

private theorem b17 : BlockCertificate "sample.part.0" 17 (Fn.sample_part_0.instrs_b17 place_sample_part_0) := by
  chat_stack_block [72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b18 : BlockCertificate "sample.part.0" 18 (Fn.sample_part_0.instrs_b18 place_sample_part_0) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b19 : BlockCertificate "sample.part.0" 19 (Fn.sample_part_0.instrs_b19 place_sample_part_0) := by
  chat_stack_block [72, 72, 72, 72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b20 : BlockCertificate "sample.part.0" 20 (Fn.sample_part_0.instrs_b20 place_sample_part_0) := by
  chat_stack_block [72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b21 : BlockCertificate "sample.part.0" 21 (Fn.sample_part_0.instrs_b21 place_sample_part_0) := by
  chat_stack_block [72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b22 : BlockCertificate "sample.part.0" 22 (Fn.sample_part_0.instrs_b22 place_sample_part_0) := by
  chat_stack_block [72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b23 : BlockCertificate "sample.part.0" 23 (Fn.sample_part_0.instrs_b23 place_sample_part_0) := by
  chat_stack_block [72, 72, 72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b24 : BlockCertificate "sample.part.0" 24 (Fn.sample_part_0.instrs_b24 place_sample_part_0) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b25 : BlockCertificate "sample.part.0" 25 (Fn.sample_part_0.instrs_b25 place_sample_part_0) := by
  chat_stack_block [72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b26 : BlockCertificate "sample.part.0" 26 (Fn.sample_part_0.instrs_b26 place_sample_part_0) := by
  chat_stack_block [72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b27 : BlockCertificate "sample.part.0" 27 (Fn.sample_part_0.instrs_b27 place_sample_part_0) := by
  chat_stack_block [72, 72, 72, 72, 72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b28 : BlockCertificate "sample.part.0" 28 (Fn.sample_part_0.instrs_b28 place_sample_part_0) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b29 : BlockCertificate "sample.part.0" 29 (Fn.sample_part_0.instrs_b29 place_sample_part_0) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b30 : BlockCertificate "sample.part.0" 30 (Fn.sample_part_0.instrs_b30 place_sample_part_0) := by
  chat_stack_block [72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b31 : BlockCertificate "sample.part.0" 31 (Fn.sample_part_0.instrs_b31 place_sample_part_0) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b32 : BlockCertificate "sample.part.0" 32 (Fn.sample_part_0.instrs_b32 place_sample_part_0) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b33 : BlockCertificate "sample.part.0" 33 (Fn.sample_part_0.instrs_b33 place_sample_part_0) := by
  chat_stack_block [72, 48, 40, 32, 24, 16, 8, 0] ends chat_return_edge 73 Fn.sample_part_0.t_b33 place_sample_part_0 slots 76

private theorem b34 : BlockCertificate "sample.part.0" 34 (Fn.sample_part_0.instrs_b34 place_sample_part_0) := by
  chat_stack_block [72, 48, 48, 40, 32, 24, 16, 8, 0] ends chat_return_edge 75 Fn.sample_part_0.t_b34 place_sample_part_0 slots 78

private theorem b35 : BlockCertificate "sample.part.0" 35 (Fn.sample_part_0.instrs_b35 place_sample_part_0) := by
  chat_stack_block [72, 72, 48, 48, 48, 40, 32, 24, 16, 8, 0] ends chat_neutral_edge 79

private theorem b36 : BlockCertificate "sample.part.0" 36 (Fn.sample_part_0.instrs_b36 place_sample_part_0) := by
  chat_stack_block [72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b37 : BlockCertificate "sample.part.0" 37 (Fn.sample_part_0.instrs_b37 place_sample_part_0) := by
  chat_stack_block [72, 72, 72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b38 : BlockCertificate "sample.part.0" 38 (Fn.sample_part_0.instrs_b38 place_sample_part_0) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b39 : BlockCertificate "sample.part.0" 39 (Fn.sample_part_0.instrs_b39 place_sample_part_0) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b40 : BlockCertificate "sample.part.0" 40 (Fn.sample_part_0.instrs_b40 place_sample_part_0) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b41 : BlockCertificate "sample.part.0" 41 (Fn.sample_part_0.instrs_b41 place_sample_part_0) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

private theorem b42 : BlockCertificate "sample.part.0" 42 (Fn.sample_part_0.instrs_b42 place_sample_part_0) := by
  chat_stack_block [72, 72, 72] ends chat_neutral_edge 4

/-- All generated blocks of `sample.part.0`, in the order used by its image certificate. -/
theorem checked : Sequence "sample.part.0" 0 Fn.sample_part_0.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.cons b19 (.cons b20 (.cons b21 (.cons b22 (.cons b23 (.cons b24 (.cons b25 (.cons b26 (.cons b27 (.cons b28 (.cons b29 (.cons b30 (.cons b31 (.cons b32 (.cons b33 (.cons b34 (.cons b35 (.cons b36 (.cons b37 (.cons b38 (.cons b39 (.cons b40 (.cons b41 (.cons b42 (.nil)))))))))))))))))))))))))))))))))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.SamplePart0
