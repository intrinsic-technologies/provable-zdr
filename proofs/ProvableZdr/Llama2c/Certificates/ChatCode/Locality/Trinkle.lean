import ProvableZdr.Llama2c.Certificates.ChatCode.Local
import ProvableZdr.Llama2c.Img.Fn.trinkle

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Trinkle
open X86.UserProcess X86Proofs.VM LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.Certificates.ChatCode.Local

set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

private theorem b0 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.trinkle.b0 π) := by
  chat_block_local Fn.trinkle.b0

private theorem b1 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.trinkle.b1 π) := by
  chat_block_local Fn.trinkle.b1

private theorem b2 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.trinkle.b2 π) := by
  chat_block_local Fn.trinkle.b2

private theorem b3 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.trinkle.b3 π) := by
  chat_block_local Fn.trinkle.b3

private theorem b4 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.trinkle.b4 π) := by
  chat_block_local Fn.trinkle.b4

private theorem b5 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.trinkle.b5 π) := by
  chat_block_local Fn.trinkle.b5

private theorem b6 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.trinkle.b6 π) := by
  chat_block_local Fn.trinkle.b6

private theorem b7 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.trinkle.b7 π) := by
  chat_block_local Fn.trinkle.b7

private theorem b8 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.trinkle.b8 π) := by
  chat_block_local Fn.trinkle.b8

private theorem b9 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.trinkle.b9 π) := by
  chat_block_local Fn.trinkle.b9

private theorem b10 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.trinkle.b10 π) := by
  chat_block_local Fn.trinkle.b10

private theorem b11 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.trinkle.b11 π) := by
  chat_block_local Fn.trinkle.b11

private theorem b12 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.trinkle.b12 π) := by
  chat_block_local Fn.trinkle.b12

private theorem b13 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.trinkle.b13 π) := by
  chat_block_local Fn.trinkle.b13

private theorem b14 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.trinkle.b14 π) := by
  chat_block_local Fn.trinkle.b14

private theorem b15 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.trinkle.b15 π) := by
  chat_block_local Fn.trinkle.b15

private theorem b16 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.trinkle.b16 π) := by
  chat_block_local Fn.trinkle.b16

private theorem b17 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.trinkle.b17 π) := by
  chat_block_local Fn.trinkle.b17

private theorem b18 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.trinkle.b18 π) := by
  chat_block_local Fn.trinkle.b18

private theorem b19 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.trinkle.b19 π) := by
  chat_block_local Fn.trinkle.b19

private theorem b20 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.trinkle.b20 π) := by
  chat_block_local Fn.trinkle.b20

private theorem b21 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.trinkle.b21 π) := by
  chat_block_local Fn.trinkle.b21

private theorem b22 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.trinkle.b22 π) := by
  chat_block_local Fn.trinkle.b22

private theorem b23 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.trinkle.b23 π) := by
  chat_block_local Fn.trinkle.b23

theorem blocks : ∀ b body, (Fn.trinkle.ir place_trinkle).blocks b = some body → ExpiryLocal code body :=
  (expiryLocal_table_node _ _ _ _ (b0 _ _) (expiryLocal_table_node _ _ _ _ (b1 _ _) (expiryLocal_table_node _ _ _ _ (b3 _ _) (expiryLocal_table_node _ _ _ _ (b7 _ _) (expiryLocal_table_node _ _ _ _ (b15 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_node _ _ _ _ (b23 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))) (expiryLocal_table_node _ _ _ _ (b11 _ _) (expiryLocal_table_node _ _ _ _ (b19 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_nil _))) (expiryLocal_table_node _ _ _ _ (b5 _ _) (expiryLocal_table_node _ _ _ _ (b9 _ _) (expiryLocal_table_node _ _ _ _ (b17 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_nil _)) (expiryLocal_table_node _ _ _ _ (b13 _ _) (expiryLocal_table_node _ _ _ _ (b21 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_nil _)))) (expiryLocal_table_node _ _ _ _ (b2 _ _) (expiryLocal_table_node _ _ _ _ (b4 _ _) (expiryLocal_table_node _ _ _ _ (b8 _ _) (expiryLocal_table_node _ _ _ _ (b16 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_nil _)) (expiryLocal_table_node _ _ _ _ (b12 _ _) (expiryLocal_table_node _ _ _ _ (b20 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_nil _))) (expiryLocal_table_node _ _ _ _ (b6 _ _) (expiryLocal_table_node _ _ _ _ (b10 _ _) (expiryLocal_table_node _ _ _ _ (b18 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_nil _)) (expiryLocal_table_node _ _ _ _ (b14 _ _) (expiryLocal_table_node _ _ _ _ (b22 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_nil _)))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Trinkle
