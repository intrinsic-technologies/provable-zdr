import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.memchr.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Memchr
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "memchr" 0 (Fn.memchr.instrs_b0 place_memchr) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b1 : BlockCertificate "memchr" 1 (Fn.memchr.instrs_b1 place_memchr) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "memchr" 2 (Fn.memchr.instrs_b2 place_memchr) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "memchr" 3 (Fn.memchr.instrs_b3 place_memchr) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "memchr" 4 (Fn.memchr.instrs_b4 place_memchr) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "memchr" 5 (Fn.memchr.instrs_b5 place_memchr) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "memchr" 6 (Fn.memchr.instrs_b6 place_memchr) := by
  chat_stack_block [0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8] ends chat_neutral_edge 59

private theorem b7 : BlockCertificate "memchr" 7 (Fn.memchr.instrs_b7 place_memchr) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b8 : BlockCertificate "memchr" 8 (Fn.memchr.instrs_b8 place_memchr) := by
  chat_stack_block [0] ends chat_return_edge 4 Fn.memchr.t_b8 place_memchr slots 56

private theorem b9 : BlockCertificate "memchr" 9 (Fn.memchr.instrs_b9 place_memchr) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b10 : BlockCertificate "memchr" 10 (Fn.memchr.instrs_b10 place_memchr) := by
  chat_stack_block [8] ends chat_neutral_edge 4

private theorem b11 : BlockCertificate "memchr" 11 (Fn.memchr.instrs_b11 place_memchr) := by
  chat_stack_block [8, 8, 8, 8] ends chat_neutral_edge 4

private theorem b12 : BlockCertificate "memchr" 12 (Fn.memchr.instrs_b12 place_memchr) := by
  chat_stack_block [8, 8, 8, 8, 8, 8, 8] ends chat_neutral_edge 4

private theorem b13 : BlockCertificate "memchr" 13 (Fn.memchr.instrs_b13 place_memchr) := by
  chat_stack_block [8, 8] ends chat_neutral_edge 4

private theorem b14 : BlockCertificate "memchr" 14 (Fn.memchr.instrs_b14 place_memchr) := by
  chat_stack_block [8, 8] ends chat_neutral_edge 4

private theorem b15 : BlockCertificate "memchr" 15 (Fn.memchr.instrs_b15 place_memchr) := by
  chat_stack_block [8, 8] ends chat_neutral_edge 4

private theorem b16 : BlockCertificate "memchr" 16 (Fn.memchr.instrs_b16 place_memchr) := by
  chat_stack_block [8, 8, 8] ends chat_neutral_edge 4

private theorem b17 : BlockCertificate "memchr" 17 (Fn.memchr.instrs_b17 place_memchr) := by
  chat_stack_block [8, 0] ends chat_return_edge 56 Fn.memchr.t_b17 place_memchr slots 59

private theorem b18 : BlockCertificate "memchr" 18 (Fn.memchr.instrs_b18 place_memchr) := by
  chat_stack_block [8, 8] ends chat_neutral_edge 4

private theorem b19 : BlockCertificate "memchr" 19 (Fn.memchr.instrs_b19 place_memchr) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b20 : BlockCertificate "memchr" 20 (Fn.memchr.instrs_b20 place_memchr) := by
  chat_stack_block [0, 0] ends chat_neutral_edge 4

private theorem b21 : BlockCertificate "memchr" 21 (Fn.memchr.instrs_b21 place_memchr) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

private theorem b22 : BlockCertificate "memchr" 22 (Fn.memchr.instrs_b22 place_memchr) := by
  chat_stack_block [0] ends chat_return_edge 4 Fn.memchr.t_b22 place_memchr slots 56

private theorem b23 : BlockCertificate "memchr" 23 (Fn.memchr.instrs_b23 place_memchr) := by
  chat_stack_block [0, 0] ends chat_return_edge 4 Fn.memchr.t_b23 place_memchr slots 58

/-- All generated blocks of `memchr`, in the order used by its image certificate. -/
theorem checked : Sequence "memchr" 0 Fn.memchr.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.cons b19 (.cons b20 (.cons b21 (.cons b22 (.cons b23 (.nil))))))))))))))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Memchr
