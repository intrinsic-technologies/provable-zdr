import ProvableZdr.Mallocng.ScratchDepth.Interior.LocalFast
import ProvableZdr.Llama2c.Img.Fn.memset
import ProvableZdr.Llama2c.Img.Link

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.Memset
open X86.UserProcess X86Proofs.VM LinuxUserProofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

private theorem b0 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memset.b0 π) := by
  local_instructions Fn.memset.b0

private theorem b1 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memset.b1 π) := by
  local_instructions Fn.memset.b1

private theorem b2 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memset.b2 π) := by
  local_instructions Fn.memset.b2

private theorem b3 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memset.b3 π) := by
  local_instructions Fn.memset.b3

private theorem b4 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memset.b4 π) := by
  local_instructions Fn.memset.b4

private theorem b5 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memset.b5 π) := by
  local_instructions Fn.memset.b5

private theorem b6 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memset.b6 π) := by
  local_instructions Fn.memset.b6

private theorem b7 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memset.b7 π) := by
  local_instructions Fn.memset.b7

private theorem b8 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memset.b8 π) := by
  local_instructions Fn.memset.b8

private theorem b9 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memset.b9 π) := by
  local_instructions Fn.memset.b9

private theorem b10 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memset.b10 π) := by
  local_instructions Fn.memset.b10

private theorem b11 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memset.b11 π) := by
  local_instructions Fn.memset.b11

private theorem b12 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memset.b12 π) := by
  local_instructions Fn.memset.b12

private theorem b13 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.memset.b13 π) := by
  local_instructions Fn.memset.b13

/-- Every registered block of `memset` commutes with an accepted timer expiry. -/
theorem blocks : ∀ b body, (Fn.memset.ir place_memset).blocks b = some body → ExpiryLocal code body :=
  (expiryLocal_table_node _ _ _ _ (b0 _ _)
    (expiryLocal_table_node _ _ _ _ (b1 _ _)
      (expiryLocal_table_node _ _ _ _ (b3 _ _)
        (expiryLocal_table_node _ _ _ _ (b7 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
        (expiryLocal_table_node _ _ _ _ (b11 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))
      (expiryLocal_table_node _ _ _ _ (b5 _ _)
        (expiryLocal_table_node _ _ _ _ (b9 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
        (expiryLocal_table_node _ _ _ _ (b13 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))))
    (expiryLocal_table_node _ _ _ _ (b2 _ _)
      (expiryLocal_table_node _ _ _ _ (b4 _ _)
        (expiryLocal_table_node _ _ _ _ (b8 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
        (expiryLocal_table_node _ _ _ _ (b12 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))
      (expiryLocal_table_node _ _ _ _ (b6 _ _)
        (expiryLocal_table_node _ _ _ _ (b10 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
        (expiryLocal_table_nil _))))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.Memset
