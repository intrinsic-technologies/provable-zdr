import ProvableZdr.Mallocng.ScratchDepth.Interior.LocalFast
import ProvableZdr.Llama2c.Img.Fn.get_meta
import ProvableZdr.Llama2c.Img.Link

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.GetMeta
open X86.UserProcess X86Proofs.VM LinuxUserProofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

private theorem b0 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b0 π) := by
  local_instructions Fn.get_meta.b0

private theorem b1 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b1 π) := by
  local_instructions Fn.get_meta.b1

private theorem b2 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b2 π) := by
  local_instructions Fn.get_meta.b2

private theorem b3 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b3 π) := by
  local_instructions Fn.get_meta.b3

private theorem b4 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b4 π) := by
  local_instructions Fn.get_meta.b4

private theorem b5 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b5 π) := by
  local_instructions Fn.get_meta.b5

private theorem b6 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b6 π) := by
  local_instructions Fn.get_meta.b6

private theorem b7 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b7 π) := by
  local_instructions Fn.get_meta.b7

private theorem b8 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b8 π) := by
  local_instructions Fn.get_meta.b8

private theorem b9 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b9 π) := by
  local_instructions Fn.get_meta.b9

private theorem b10 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b10 π) := by
  local_instructions Fn.get_meta.b10

private theorem b11 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b11 π) := by
  local_instructions Fn.get_meta.b11

private theorem b12 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b12 π) := by
  local_instructions Fn.get_meta.b12

private theorem b13 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b13 π) := by
  local_instructions Fn.get_meta.b13

private theorem b14 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b14 π) := by
  local_instructions Fn.get_meta.b14

private theorem b15 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b15 π) := by
  local_instructions Fn.get_meta.b15

private theorem b16 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b16 π) := by
  local_instructions Fn.get_meta.b16

private theorem b17 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b17 π) := by
  local_instructions Fn.get_meta.b17

private theorem b18 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b18 π) := by
  local_instructions Fn.get_meta.b18

private theorem b19 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b19 π) := by
  local_instructions Fn.get_meta.b19

private theorem b20 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b20 π) := by
  local_instructions Fn.get_meta.b20

private theorem b21 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b21 π) := by
  local_instructions Fn.get_meta.b21

private theorem b22 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b22 π) := by
  local_instructions Fn.get_meta.b22

private theorem b23 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b23 π) := by
  local_instructions Fn.get_meta.b23

private theorem b24 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b24 π) := by
  local_instructions Fn.get_meta.b24

private theorem b25 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b25 π) := by
  local_instructions Fn.get_meta.b25

private theorem b26 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b26 π) := by
  local_instructions Fn.get_meta.b26

private theorem b27 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.get_meta.b27 π) := by
  local_instructions Fn.get_meta.b27

/-- Every registered block of `get_meta` commutes with an accepted timer expiry. -/
theorem blocks : ∀ b body, (Fn.get_meta.ir place_get_meta).blocks b = some body → ExpiryLocal code body :=
  (expiryLocal_table_node _ _ _ _ (b0 _ _)
    (expiryLocal_table_node _ _ _ _ (b1 _ _)
      (expiryLocal_table_node _ _ _ _ (b3 _ _)
        (expiryLocal_table_node _ _ _ _ (b7 _ _)
          (expiryLocal_table_node _ _ _ _ (b15 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
          (expiryLocal_table_node _ _ _ _ (b23 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))
        (expiryLocal_table_node _ _ _ _ (b11 _ _)
          (expiryLocal_table_node _ _ _ _ (b19 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
          (expiryLocal_table_node _ _ _ _ (b27 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))))
      (expiryLocal_table_node _ _ _ _ (b5 _ _)
        (expiryLocal_table_node _ _ _ _ (b9 _ _)
          (expiryLocal_table_node _ _ _ _ (b17 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
          (expiryLocal_table_node _ _ _ _ (b25 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))
        (expiryLocal_table_node _ _ _ _ (b13 _ _)
          (expiryLocal_table_node _ _ _ _ (b21 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
          (expiryLocal_table_nil _))))
    (expiryLocal_table_node _ _ _ _ (b2 _ _)
      (expiryLocal_table_node _ _ _ _ (b4 _ _)
        (expiryLocal_table_node _ _ _ _ (b8 _ _)
          (expiryLocal_table_node _ _ _ _ (b16 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
          (expiryLocal_table_node _ _ _ _ (b24 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))
        (expiryLocal_table_node _ _ _ _ (b12 _ _)
          (expiryLocal_table_node _ _ _ _ (b20 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
          (expiryLocal_table_nil _)))
      (expiryLocal_table_node _ _ _ _ (b6 _ _)
        (expiryLocal_table_node _ _ _ _ (b10 _ _)
          (expiryLocal_table_node _ _ _ _ (b18 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
          (expiryLocal_table_node _ _ _ _ (b26 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))
        (expiryLocal_table_node _ _ _ _ (b14 _ _)
          (expiryLocal_table_node _ _ _ _ (b22 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
          (expiryLocal_table_nil _)))))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.GetMeta
