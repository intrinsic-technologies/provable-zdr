import ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt
import ProvableZdr.Llama2c.Img.Fn.cycle.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Cycle
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge ProvableZdr.Llama2c.Certificates.ChatCode.RexEdge ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificateExt (Fn.cycle.ir place_cycle) "cycle" 0 (Fn.cycle.instrs_b0 place_cycle) := by
  chat_stack_block_ext [0, 0] ends chat_neutral_edge 4

private theorem b1 : BlockCertificateExt (Fn.cycle.ir place_cycle) "cycle" 1 (Fn.cycle.instrs_b1 place_cycle) := by
  chat_stack_block_ext [0, 8, 8, 8, 16, 16, 24, 24, 32, 40, 296, 296] ends chat_neutral_edge 73

private theorem b2 : BlockCertificateExt (Fn.cycle.ir place_cycle) "cycle" 2 (Fn.cycle.instrs_b2 place_cycle) := by
  chat_stack_block_ext [296, 296, 296, 296] ends chat_call_edge 4 Fn.cycle.t_b2 place_cycle slots 61

private theorem b3 : BlockCertificateExt (Fn.cycle.ir place_cycle) "cycle" 3 (Fn.cycle.instrs_b3 place_cycle) := by
  chat_stack_block_ext [296, 296] ends chat_neutral_edge 4

private theorem b4 : BlockCertificateExt (Fn.cycle.ir place_cycle) "cycle" 4 (Fn.cycle.instrs_b4 place_cycle) := by
  chat_stack_block_ext [296, 296] ends chat_neutral_edge 4

private theorem b5 : BlockCertificateExt (Fn.cycle.ir place_cycle) "cycle" 5 (Fn.cycle.instrs_b5 place_cycle) := by
  chat_stack_block_ext [296] ends chat_neutral_edge 4

private theorem b6 : BlockCertificateExt (Fn.cycle.ir place_cycle) "cycle" 6 (Fn.cycle.instrs_b6 place_cycle) := by
  chat_stack_block_ext [296, 296] ends chat_neutral_edge 4

private theorem b7 : BlockCertificateExt (Fn.cycle.ir place_cycle) "cycle" 7 (Fn.cycle.instrs_b7 place_cycle) := by
  chat_stack_block_ext [296, 296, 296, 296, 296, 296, 296, 296] ends chat_call_edge 4 Fn.cycle.t_b7 place_cycle slots 70

private theorem b8 : BlockCertificateExt (Fn.cycle.ir place_cycle) "cycle" 8 (Fn.cycle.instrs_b8 place_cycle) := by
  chat_stack_block_ext [296] ends chat_neutral_edge 4

private theorem b9 : BlockCertificateExt (Fn.cycle.ir place_cycle) "cycle" 9 (Fn.cycle.instrs_b9 place_cycle) := by
  chat_stack_block_ext [296, 40, 32, 24, 16, 8, 0] ends chat_return_edge 70 Fn.cycle.t_b9 place_cycle slots 73

private theorem b10 : BlockCertificateExt (Fn.cycle.ir place_cycle) "cycle" 10 (Fn.cycle.instrs_b10 place_cycle) := by
  chat_stack_block_ext [0] ends chat_return_edge 4 Fn.cycle.t_b10 place_cycle slots 56

/-- All generated blocks of `cycle`, in the order used by its image certificate. -/
theorem checked : SequenceExt (Fn.cycle.ir place_cycle) "cycle" 0 Fn.cycle.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.nil)))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Cycle
