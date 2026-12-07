import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.__lockfile.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Lockfile
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "__lockfile" 0 (Fn.__lockfile.instrs_b0 place___lockfile) := by
  chat_stack_block [0, 0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b1 : BlockCertificate "__lockfile" 1 (Fn.__lockfile.instrs_b1 place___lockfile) := by
  chat_stack_block [0, 0, 0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "__lockfile" 2 (Fn.__lockfile.instrs_b2 place___lockfile) := by
  chat_stack_block [0, 8, 8, 8] ends chat_neutral_edge 55

private theorem b3 : BlockCertificate "__lockfile" 3 (Fn.__lockfile.instrs_b3 place___lockfile) := by
  chat_stack_block [8, 8, 0] ends chat_return_edge 58 Fn.__lockfile.t_b3 place___lockfile slots 61

private theorem b4 : BlockCertificate "__lockfile" 4 (Fn.__lockfile.instrs_b4 place___lockfile) := by
  chat_stack_block [8, 8, 8, 8] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "__lockfile" 5 (Fn.__lockfile.instrs_b5 place___lockfile) := by
  chat_stack_block [8, 8, 8, 8, 8] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "__lockfile" 6 (Fn.__lockfile.instrs_b6 place___lockfile) := by
  chat_stack_block [8, 8, 8, 8] ends chat_neutral_edge 4

private theorem b7 : BlockCertificate "__lockfile" 7 (Fn.__lockfile.instrs_b7 place___lockfile) := by
  chat_stack_block [8, 8, 8, 8] ends chat_neutral_edge 4

private theorem b8 : BlockCertificate "__lockfile" 8 (Fn.__lockfile.instrs_b8 place___lockfile) := by
  chat_stack_block [8] ends chat_neutral_edge 4

private theorem b9 : BlockCertificate "__lockfile" 9 (Fn.__lockfile.instrs_b9 place___lockfile) := by
  chat_stack_block [8, 8] ends chat_neutral_edge 4

private theorem b10 : BlockCertificate "__lockfile" 10 (Fn.__lockfile.instrs_b10 place___lockfile) := by
  chat_stack_block [8, 8, 8] ends chat_neutral_edge 4

private theorem b11 : BlockCertificate "__lockfile" 11 (Fn.__lockfile.instrs_b11 place___lockfile) := by
  chat_stack_block [8] ends chat_neutral_edge 4

private theorem b12 : BlockCertificate "__lockfile" 12 (Fn.__lockfile.instrs_b12 place___lockfile) := by
  chat_stack_block [8] ends chat_neutral_edge 4

private theorem b13 : BlockCertificate "__lockfile" 13 (Fn.__lockfile.instrs_b13 place___lockfile) := by
  chat_stack_block [0] ends chat_neutral_edge 4

private theorem b14 : BlockCertificate "__lockfile" 14 (Fn.__lockfile.instrs_b14 place___lockfile) := by
  chat_stack_block [0] ends chat_return_edge 4 Fn.__lockfile.t_b14 place___lockfile slots 56

/-- All generated blocks of `__lockfile`, in the order used by its image certificate. -/
theorem checked : Sequence "__lockfile" 0 Fn.__lockfile.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.nil)))))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Lockfile
