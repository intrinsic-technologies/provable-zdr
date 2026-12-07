import ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt
import ProvableZdr.Llama2c.Img.Fn.pad_part_0.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.PadPart0
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge ProvableZdr.Llama2c.Certificates.ChatCode.RexEdge ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificateExt (Fn.pad_part_0.ir place_pad_part_0) "pad.part.0" 0 (Fn.pad_part_0.instrs_b0 place_pad_part_0) := by
  chat_stack_block_ext [0, 8, 8, 8, 16, 16, 16, 24, 24, 32, 32, 296, 296, 296, 296, 296] ends chat_call_edge 75 Fn.pad_part_0.t_b0 place_pad_part_0 slots 87

private theorem b1 : BlockCertificateExt (Fn.pad_part_0.ir place_pad_part_0) "pad.part.0" 1 (Fn.pad_part_0.instrs_b1 place_pad_part_0) := by
  chat_stack_block_ext [296, 296] ends chat_neutral_edge 4

private theorem b2 : BlockCertificateExt (Fn.pad_part_0.ir place_pad_part_0) "pad.part.0" 2 (Fn.pad_part_0.instrs_b2 place_pad_part_0) := by
  chat_stack_block_ext [296] ends chat_neutral_edge 4

private theorem b3 : BlockCertificateExt (Fn.pad_part_0.ir place_pad_part_0) "pad.part.0" 3 (Fn.pad_part_0.instrs_b3 place_pad_part_0) := by
  chat_stack_block_ext [296, 296, 296, 296] ends chat_neutral_edge 4

private theorem b4 : BlockCertificateExt (Fn.pad_part_0.ir place_pad_part_0) "pad.part.0" 4 (Fn.pad_part_0.instrs_b4 place_pad_part_0) := by
  chat_stack_block_ext [296, 296] ends chat_neutral_edge 4

private theorem b5 : BlockCertificateExt (Fn.pad_part_0.ir place_pad_part_0) "pad.part.0" 5 (Fn.pad_part_0.instrs_b5 place_pad_part_0) := by
  chat_stack_block_ext [296, 296, 296, 296] ends chat_call_edge 4 Fn.pad_part_0.t_b5 place_pad_part_0 slots 61

private theorem b6 : BlockCertificateExt (Fn.pad_part_0.ir place_pad_part_0) "pad.part.0" 6 (Fn.pad_part_0.instrs_b6 place_pad_part_0) := by
  chat_stack_block_ext [296, 296] ends chat_neutral_edge 4

private theorem b7 : BlockCertificateExt (Fn.pad_part_0.ir place_pad_part_0) "pad.part.0" 7 (Fn.pad_part_0.instrs_b7 place_pad_part_0) := by
  chat_stack_block_ext [296, 296] ends chat_neutral_edge 4

private theorem b8 : BlockCertificateExt (Fn.pad_part_0.ir place_pad_part_0) "pad.part.0" 8 (Fn.pad_part_0.instrs_b8 place_pad_part_0) := by
  chat_stack_block_ext [296, 32, 24, 16, 8, 0] ends chat_return_edge 67 Fn.pad_part_0.t_b8 place_pad_part_0 slots 70

private theorem b9 : BlockCertificateExt (Fn.pad_part_0.ir place_pad_part_0) "pad.part.0" 9 (Fn.pad_part_0.instrs_b9 place_pad_part_0) := by
  chat_stack_block_ext [296, 296, 296, 296] ends chat_call_edge 4 Fn.pad_part_0.t_b9 place_pad_part_0 slots 61

private theorem b10 : BlockCertificateExt (Fn.pad_part_0.ir place_pad_part_0) "pad.part.0" 10 (Fn.pad_part_0.instrs_b10 place_pad_part_0) := by
  chat_stack_block_ext [296] ends chat_neutral_edge 4

/-- All generated blocks of `pad.part.0`, in the order used by its image certificate. -/
theorem checked : SequenceExt (Fn.pad_part_0.ir place_pad_part_0) "pad.part.0" 0 Fn.pad_part_0.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.nil)))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.PadPart0
