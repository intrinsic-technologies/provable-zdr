import ProvableZdr.Mallocng.ScratchDepth.Interior.LocalFast
import ProvableZdr.Llama2c.Img.Fn.__errno_location
import ProvableZdr.Llama2c.Img.Link

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.ErrnoLocation
open X86.UserProcess X86Proofs.VM LinuxUserProofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

private theorem b0 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__errno_location.b0 π) := by
  local_instructions Fn.__errno_location.b0

/-- Every registered block of `__errno_location` commutes with an accepted timer expiry. -/
theorem blocks : ∀ b body, (Fn.__errno_location.ir place___errno_location).blocks b = some body → ExpiryLocal code body :=
  (expiryLocal_table_node _ _ _ _ (b0 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.ErrnoLocation
