import ProvableZdr.Llama2c.Certificates.ChatCode.Local
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Locality.RemPio2Large.Part3
open X86.UserProcess X86Proofs.VM LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.Certificates.ChatCode.Local

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

theorem b120 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__rem_pio2_large.b120 π) := by
  chat_block_local Fn.__rem_pio2_large.b120

theorem b121 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__rem_pio2_large.b121 π) := by
  chat_block_local Fn.__rem_pio2_large.b121

theorem b122 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__rem_pio2_large.b122 π) := by
  chat_block_local Fn.__rem_pio2_large.b122

end ProvableZdr.Llama2c.Certificates.ChatCode.Locality.RemPio2Large.Part3
