import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.compare_tokens.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.CompareTokens
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "compare_tokens" 0 (Fn.compare_tokens.instrs_b0 place_compare_tokens) := by
  chat_stack_block [0, 0, 0] ends chat_neutral_edge 4

/-- All generated blocks of `compare_tokens`, in the order used by its image certificate. -/
theorem checked : Sequence "compare_tokens" 0 Fn.compare_tokens.instrs_from0 :=
  .cons b0 (.nil)

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.CompareTokens
