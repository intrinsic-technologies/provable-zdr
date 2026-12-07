import ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt
import ProvableZdr.Llama2c.Img.Fn.pop_arg.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.PopArg
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge ProvableZdr.Llama2c.Certificates.ChatCode.RexEdge ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 0 (Fn.pop_arg.instrs_b0 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b1 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 1 (Fn.pop_arg.instrs_b1 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b2 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 2 (Fn.pop_arg.instrs_b2 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0] ends chat_neutral_edge 4

private theorem b3 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 3 (Fn.pop_arg.instrs_b3 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b4 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 4 (Fn.pop_arg.instrs_b4 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0] ends chat_return_edge 4 Fn.pop_arg.t_b4 place_pop_arg slots 59

private theorem b5 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 5 (Fn.pop_arg.instrs_b5 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b6 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 6 (Fn.pop_arg.instrs_b6 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0] ends chat_neutral_edge 4

private theorem b7 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 7 (Fn.pop_arg.instrs_b7 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b8 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 8 (Fn.pop_arg.instrs_b8 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0] ends chat_return_edge 4 Fn.pop_arg.t_b8 place_pop_arg slots 59

private theorem b9 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 9 (Fn.pop_arg.instrs_b9 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b10 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 10 (Fn.pop_arg.instrs_b10 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0] ends chat_neutral_edge 4

private theorem b11 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 11 (Fn.pop_arg.instrs_b11 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b12 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 12 (Fn.pop_arg.instrs_b12 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0] ends chat_return_edge 4 Fn.pop_arg.t_b12 place_pop_arg slots 59

private theorem b13 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 13 (Fn.pop_arg.instrs_b13 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b14 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 14 (Fn.pop_arg.instrs_b14 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0] ends chat_neutral_edge 4

private theorem b15 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 15 (Fn.pop_arg.instrs_b15 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b16 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 16 (Fn.pop_arg.instrs_b16 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0] ends chat_return_edge 4 Fn.pop_arg.t_b16 place_pop_arg slots 59

private theorem b17 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 17 (Fn.pop_arg.instrs_b17 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b18 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 18 (Fn.pop_arg.instrs_b18 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0] ends chat_neutral_edge 4

private theorem b19 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 19 (Fn.pop_arg.instrs_b19 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b20 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 20 (Fn.pop_arg.instrs_b20 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0] ends chat_return_edge 4 Fn.pop_arg.t_b20 place_pop_arg slots 59

private theorem b21 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 21 (Fn.pop_arg.instrs_b21 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b22 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 22 (Fn.pop_arg.instrs_b22 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0] ends chat_neutral_edge 4

private theorem b23 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 23 (Fn.pop_arg.instrs_b23 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b24 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 24 (Fn.pop_arg.instrs_b24 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0] ends chat_return_edge 4 Fn.pop_arg.t_b24 place_pop_arg slots 59

private theorem b25 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 25 (Fn.pop_arg.instrs_b25 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b26 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 26 (Fn.pop_arg.instrs_b26 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0] ends chat_neutral_edge 4

private theorem b27 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 27 (Fn.pop_arg.instrs_b27 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b28 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 28 (Fn.pop_arg.instrs_b28 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0] ends chat_return_edge 4 Fn.pop_arg.t_b28 place_pop_arg slots 59

private theorem b29 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 29 (Fn.pop_arg.instrs_b29 place_pop_arg) := by
  chat_stack_block_ext [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b30 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 30 (Fn.pop_arg.instrs_b30 place_pop_arg) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.pop_arg.instrs_b30 place_pop_arg).map) live |>.elim

private theorem b31 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 31 (Fn.pop_arg.instrs_b31 place_pop_arg) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.pop_arg.instrs_b31 place_pop_arg).map) live |>.elim

private theorem b32 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 32 (Fn.pop_arg.instrs_b32 place_pop_arg) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.pop_arg.instrs_b32 place_pop_arg).map) live |>.elim

private theorem b33 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 33 (Fn.pop_arg.instrs_b33 place_pop_arg) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.pop_arg.instrs_b33 place_pop_arg).map) live |>.elim

private theorem b34 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 34 (Fn.pop_arg.instrs_b34 place_pop_arg) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.pop_arg.instrs_b34 place_pop_arg).map) live |>.elim

private theorem b35 : BlockCertificateExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 35 (Fn.pop_arg.instrs_b35 place_pop_arg) := by
  chat_stack_block_ext [0] ends chat_return_edge 4 Fn.pop_arg.t_b35 place_pop_arg slots 56

/-- All generated blocks of `pop_arg`, in the order used by its image certificate. -/
theorem checked : SequenceExt (Fn.pop_arg.ir place_pop_arg) "pop_arg" 0 Fn.pop_arg.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.cons b19 (.cons b20 (.cons b21 (.cons b22 (.cons b23 (.cons b24 (.cons b25 (.cons b26 (.cons b27 (.cons b28 (.cons b29 (.cons b30 (.cons b31 (.cons b32 (.cons b33 (.cons b34 (.cons b35 (.nil))))))))))))))))))))))))))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.PopArg
