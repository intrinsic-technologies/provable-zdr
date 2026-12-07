import ProvableZdr.Mallocng.ScratchDepth.Interior.LocalFast
import ProvableZdr.Llama2c.Img.Fn.__lock
import ProvableZdr.Llama2c.Img.Link

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.Lock
open X86.UserProcess X86Proofs.VM LinuxUserProofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

private theorem b0 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__lock.b0 π) := by
  local_instructions Fn.__lock.b0

private theorem b1 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__lock.b1 π) := by
  local_instructions Fn.__lock.b1

private theorem b2 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__lock.b2 π) := by
  local_instructions Fn.__lock.b2

private theorem b3 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__lock.b3 π) := by
  local_instructions Fn.__lock.b3

private theorem b4 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__lock.b4 π) := by
  local_instructions Fn.__lock.b4

private theorem b5 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__lock.b5 π) := by
  local_instructions Fn.__lock.b5

private theorem b6 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__lock.b6 π) := by
  local_instructions Fn.__lock.b6

private theorem b7 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__lock.b7 π) := by
  local_instructions Fn.__lock.b7

private theorem b8 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__lock.b8 π) := by
  local_instructions Fn.__lock.b8

private theorem b9 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__lock.b9 π) := by
  local_instructions Fn.__lock.b9

private theorem b10 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__lock.b10 π) := by
  local_instructions Fn.__lock.b10

private theorem b11 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__lock.b11 π) := by
  local_instructions Fn.__lock.b11

private theorem b12 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__lock.b12 π) := by
  local_instructions Fn.__lock.b12

private theorem b13 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__lock.b13 π) := by
  local_instructions Fn.__lock.b13

private theorem b14 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__lock.b14 π) := by
  local_instructions Fn.__lock.b14

private theorem b15 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__lock.b15 π) := by
  local_instructions Fn.__lock.b15

private theorem b16 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__lock.b16 π) := by
  local_instructions Fn.__lock.b16

private theorem b17 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__lock.b17 π) := by
  local_instructions Fn.__lock.b17

private theorem b18 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__lock.b18 π) := by
  local_instructions Fn.__lock.b18

private theorem b19 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__lock.b19 π) := by
  local_instructions Fn.__lock.b19

/-- Every registered block of `__lock` commutes with an accepted timer expiry. -/
theorem blocks : ∀ b body, (Fn.__lock.ir place___lock).blocks b = some body → ExpiryLocal code body :=
  (expiryLocal_table_node _ _ _ _ (b0 _ _)
    (expiryLocal_table_node _ _ _ _ (b1 _ _)
      (expiryLocal_table_node _ _ _ _ (b3 _ _)
        (expiryLocal_table_node _ _ _ _ (b7 _ _)
          (expiryLocal_table_node _ _ _ _ (b15 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
          (expiryLocal_table_nil _))
        (expiryLocal_table_node _ _ _ _ (b11 _ _)
          (expiryLocal_table_node _ _ _ _ (b19 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
          (expiryLocal_table_nil _)))
      (expiryLocal_table_node _ _ _ _ (b5 _ _)
        (expiryLocal_table_node _ _ _ _ (b9 _ _)
          (expiryLocal_table_node _ _ _ _ (b17 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
          (expiryLocal_table_nil _))
        (expiryLocal_table_node _ _ _ _ (b13 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))))
    (expiryLocal_table_node _ _ _ _ (b2 _ _)
      (expiryLocal_table_node _ _ _ _ (b4 _ _)
        (expiryLocal_table_node _ _ _ _ (b8 _ _)
          (expiryLocal_table_node _ _ _ _ (b16 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
          (expiryLocal_table_nil _))
        (expiryLocal_table_node _ _ _ _ (b12 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))
      (expiryLocal_table_node _ _ _ _ (b6 _ _)
        (expiryLocal_table_node _ _ _ _ (b10 _ _)
          (expiryLocal_table_node _ _ _ _ (b18 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
          (expiryLocal_table_nil _))
        (expiryLocal_table_node _ _ _ _ (b14 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.Lock
