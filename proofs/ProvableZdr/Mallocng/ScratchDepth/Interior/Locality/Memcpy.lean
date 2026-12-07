import ProvableZdr.Mallocng.ScratchDepth.Interior.LocalFast
import ProvableZdr.Llama2c.Img.Fn.memcpy
import ProvableZdr.Llama2c.Img.Link

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.Memcpy
open X86.UserProcess X86Proofs.VM LinuxUserProofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

private theorem b0 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memcpy.b0 π) := by
  local_instructions Fn.memcpy.b0

private theorem b1 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memcpy.b1 π) := by
  local_instructions Fn.memcpy.b1

private theorem b2 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memcpy.b2 π) := by
  local_instructions Fn.memcpy.b2

private theorem b3 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memcpy.b3 π) := by
  local_instructions Fn.memcpy.b3

private theorem b4 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memcpy.b4 π) := by
  local_instructions Fn.memcpy.b4

private theorem b5 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memcpy.b5 π) := by
  local_instructions Fn.memcpy.b5

private theorem b6 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memcpy.b6 π) := by
  local_instructions Fn.memcpy.b6

private theorem b7 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memcpy.b7 π) := by
  local_instructions Fn.memcpy.b7

/-- Every registered block of `memcpy` commutes with an accepted timer expiry. -/
theorem blocks : ∀ b body, (Fn.memcpy.ir place_memcpy).blocks b = some body → ExpiryLocal code body :=
  (expiryLocal_table_node _ _ _ _ (b0 _ _)
    (expiryLocal_table_node _ _ _ _ (b1 _ _)
      (expiryLocal_table_node _ _ _ _ (b3 _ _)
        (expiryLocal_table_node _ _ _ _ (b7 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
        (expiryLocal_table_nil _))
      (expiryLocal_table_node _ _ _ _ (b5 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))
    (expiryLocal_table_node _ _ _ _ (b2 _ _)
      (expiryLocal_table_node _ _ _ _ (b4 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
      (expiryLocal_table_node _ _ _ _ (b6 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.Memcpy
