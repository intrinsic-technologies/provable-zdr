import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.bsearch.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Bsearch
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "bsearch" 0 (Fn.bsearch.instrs_b0 place_bsearch) := by
  chat_stack_block [0, 8, 8, 16, 24, 24, 32, 32, 40, 48, 48, 72, 72] ends chat_neutral_edge 75

private theorem b1 : BlockCertificate "bsearch" 1 (Fn.bsearch.instrs_b1 place_bsearch) := by
  chat_stack_block [72] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "bsearch" 2 (Fn.bsearch.instrs_b2 place_bsearch) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "bsearch" 3 (Fn.bsearch.instrs_b3 place_bsearch) := by
  chat_stack_block [72, 72, 72, 72, 72, 72, 72, 72] ends chat_switch_call_edge 4 Fn.bsearch.t_b3 place_bsearch slots 70

private theorem b4 : BlockCertificate "bsearch" 4 (Fn.bsearch.instrs_b4 place_bsearch) := by
  chat_stack_block [72, 72] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "bsearch" 5 (Fn.bsearch.instrs_b5 place_bsearch) := by
  chat_stack_block [72] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "bsearch" 6 (Fn.bsearch.instrs_b6 place_bsearch) := by
  chat_stack_block [72, 72, 72, 72] ends chat_neutral_edge 4

private theorem b7 : BlockCertificate "bsearch" 7 (Fn.bsearch.instrs_b7 place_bsearch) := by
  chat_stack_block [72] ends chat_neutral_edge 4

private theorem b8 : BlockCertificate "bsearch" 8 (Fn.bsearch.instrs_b8 place_bsearch) := by
  chat_stack_block [72, 48, 48, 40, 32, 24, 16, 8, 0] ends chat_return_edge 75 Fn.bsearch.t_b8 place_bsearch slots 78

/-- All generated blocks of `bsearch`, in the order used by its image certificate. -/
theorem checked : Sequence "bsearch" 0 Fn.bsearch.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.nil)))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Bsearch
