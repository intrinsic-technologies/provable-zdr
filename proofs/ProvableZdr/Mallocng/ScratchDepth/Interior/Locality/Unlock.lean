import ProvableZdr.Mallocng.ScratchDepth.Interior.LocalFast
import ProvableZdr.Llama2c.Img.Fn.__unlock
import ProvableZdr.Llama2c.Img.Link

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.Unlock
open X86.UserProcess X86Proofs.VM LinuxUserProofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

private theorem b0 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__unlock.b0 π) := by
  local_instructions Fn.__unlock.b0

private theorem b1 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__unlock.b1 π) := by
  local_instructions Fn.__unlock.b1

private theorem b2 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__unlock.b2 π) := by
  local_instructions Fn.__unlock.b2

private theorem b3 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__unlock.b3 π) := by
  local_instructions Fn.__unlock.b3

private theorem b4 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__unlock.b4 π) := by
  local_instructions Fn.__unlock.b4

private theorem b5 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__unlock.b5 π) := by
  local_instructions Fn.__unlock.b5

private theorem b6 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__unlock.b6 π) := by
  local_instructions Fn.__unlock.b6

private theorem b7 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__unlock.b7 π) := by
  local_instructions Fn.__unlock.b7

private theorem b8 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__unlock.b8 π) := by
  local_instructions Fn.__unlock.b8

/-- Every registered block of `__unlock` commutes with an accepted timer expiry. -/
theorem blocks : ∀ b body, (Fn.__unlock.ir place___unlock).blocks b = some body → ExpiryLocal code body :=
  (expiryLocal_table_node _ _ _ _ (b0 _ _)
    (expiryLocal_table_node _ _ _ _ (b1 _ _)
      (expiryLocal_table_node _ _ _ _ (b3 _ _)
        (expiryLocal_table_node _ _ _ _ (b7 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
        (expiryLocal_table_nil _))
      (expiryLocal_table_node _ _ _ _ (b5 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))
    (expiryLocal_table_node _ _ _ _ (b2 _ _)
      (expiryLocal_table_node _ _ _ _ (b4 _ _)
        (expiryLocal_table_node _ _ _ _ (b8 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
        (expiryLocal_table_nil _))
      (expiryLocal_table_node _ _ _ _ (b6 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.Unlock
