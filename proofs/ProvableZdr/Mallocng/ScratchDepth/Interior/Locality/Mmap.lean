import ProvableZdr.Mallocng.ScratchDepth.Interior.LocalFast
import ProvableZdr.Llama2c.Img.Fn.__mmap
import ProvableZdr.Llama2c.Img.Link

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.Mmap
open X86.UserProcess X86Proofs.VM LinuxUserProofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

private theorem b0 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__mmap.b0 π) := by
  local_instructions Fn.__mmap.b0

private theorem b1 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__mmap.b1 π) := by
  local_instructions Fn.__mmap.b1

private theorem b2 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__mmap.b2 π) := by
  local_instructions Fn.__mmap.b2

private theorem b3 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__mmap.b3 π) := by
  local_instructions Fn.__mmap.b3

private theorem b4 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__mmap.b4 π) := by
  local_instructions Fn.__mmap.b4

private theorem b5 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__mmap.b5 π) := by
  local_instructions Fn.__mmap.b5

private theorem b6 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__mmap.b6 π) := by
  local_instructions Fn.__mmap.b6

private theorem b7 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__mmap.b7 π) := by
  local_instructions Fn.__mmap.b7

private theorem b8 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__mmap.b8 π) := by
  local_instructions Fn.__mmap.b8

private theorem b9 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__mmap.b9 π) := by
  local_instructions Fn.__mmap.b9

private theorem b10 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__mmap.b10 π) := by
  local_instructions Fn.__mmap.b10

private theorem b11 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__mmap.b11 π) := by
  local_instructions Fn.__mmap.b11

private theorem b12 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__mmap.b12 π) := by
  local_instructions Fn.__mmap.b12

private theorem b13 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__mmap.b13 π) := by
  local_instructions Fn.__mmap.b13

private theorem b14 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__mmap.b14 π) := by
  local_instructions Fn.__mmap.b14

private theorem b15 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__mmap.b15 π) := by
  local_instructions Fn.__mmap.b15

/-- Every registered block of `__mmap` commutes with an accepted timer expiry. -/
theorem blocks : ∀ b body, (Fn.__mmap.ir place___mmap).blocks b = some body → ExpiryLocal code body :=
  (expiryLocal_table_node _ _ _ _ (b0 _ _)
    (expiryLocal_table_node _ _ _ _ (b1 _ _)
      (expiryLocal_table_node _ _ _ _ (b3 _ _)
        (expiryLocal_table_node _ _ _ _ (b7 _ _)
          (expiryLocal_table_node _ _ _ _ (b15 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
          (expiryLocal_table_nil _))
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
        (expiryLocal_table_node _ _ _ _ (b14 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.Mmap
