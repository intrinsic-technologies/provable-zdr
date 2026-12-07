import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.close_file.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.CloseFile
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "close_file" 0 (Fn.close_file.instrs_b0 place_close_file) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b1 : BlockCertificate "close_file" 1 (Fn.close_file.instrs_b1 place_close_file) := by
  chat_stack_block [0, 8, 8, 8, 8] ends chat_neutral_edge 55

private theorem b2 : BlockCertificate "close_file" 2 (Fn.close_file.instrs_b2 place_close_file) := by
  chat_stack_block [8, 8, 8] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "close_file" 3 (Fn.close_file.instrs_b3 place_close_file) := by
  chat_stack_block [8, 8, 8, 8] ends chat_switch_call_edge 4 Fn.close_file.t_b3 place_close_file slots 62

private theorem b4 : BlockCertificate "close_file" 4 (Fn.close_file.instrs_b4 place_close_file) := by
  chat_stack_block [8, 8, 8, 8] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "close_file" 5 (Fn.close_file.instrs_b5 place_close_file) := by
  chat_stack_block [8, 8, 8, 8, 8, 0] ends chat_neutral_edge 64

private theorem b6 : BlockCertificate "close_file" 6 (Fn.close_file.instrs_b6 place_close_file) := by
  chat_stack_block [8] ends chat_call_edge 4 Fn.close_file.t_b6 place_close_file slots 55

private theorem b7 : BlockCertificate "close_file" 7 (Fn.close_file.instrs_b7 place_close_file) := by
  chat_stack_block [8] ends chat_neutral_edge 4

private theorem b8 : BlockCertificate "close_file" 8 (Fn.close_file.instrs_b8 place_close_file) := by
  chat_stack_block [8, 0] ends chat_return_edge 56 Fn.close_file.t_b8 place_close_file slots 59

private theorem b9 : BlockCertificate "close_file" 9 (Fn.close_file.instrs_b9 place_close_file) := by
  chat_stack_block [0] ends chat_return_edge 4 Fn.close_file.t_b9 place_close_file slots 56

/-- All generated blocks of `close_file`, in the order used by its image certificate. -/
theorem checked : Sequence "close_file" 0 Fn.close_file.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.nil))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.CloseFile
