import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.floor.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Floor
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "floor" 0 (Fn.floor.instrs_b0 place_floor) := by
  chat_stack_block [0, 0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b1 : BlockCertificate "floor" 1 (Fn.floor.instrs_b1 place_floor) := by
  chat_stack_block [0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "floor" 2 (Fn.floor.instrs_b2 place_floor) := by
  chat_stack_block [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "floor" 3 (Fn.floor.instrs_b3 place_floor) := by
  chat_stack_block [0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "floor" 4 (Fn.floor.instrs_b4 place_floor) := by
  chat_stack_block [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "floor" 5 (Fn.floor.instrs_b5 place_floor) := by
  chat_stack_block [0] ends chat_return_edge 4 Fn.floor.t_b5 place_floor slots 56

private theorem b6 : BlockCertificate "floor" 6 (Fn.floor.instrs_b6 place_floor) := by
  chat_stack_block [0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b7 : BlockCertificate "floor" 7 (Fn.floor.instrs_b7 place_floor) := by
  chat_stack_block [0, 0, 0] ends chat_return_edge 4 Fn.floor.t_b7 place_floor slots 59

private theorem b8 : BlockCertificate "floor" 8 (Fn.floor.instrs_b8 place_floor) := by
  chat_stack_block [0, 0, 0] ends chat_return_edge 4 Fn.floor.t_b8 place_floor slots 59

private theorem b9 : BlockCertificate "floor" 9 (Fn.floor.instrs_b9 place_floor) := by
  chat_stack_block [0, 0] ends chat_return_edge 4 Fn.floor.t_b9 place_floor slots 59

/-- All generated blocks of `floor`, in the order used by its image certificate. -/
theorem checked : Sequence "floor" 0 Fn.floor.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.nil))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Floor
