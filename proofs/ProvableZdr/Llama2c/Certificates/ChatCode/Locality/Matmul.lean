import ProvableZdr.Llama2c.Certificates.ChatCode.Local
import ProvableZdr.Llama2c.Img.Fn.matmul

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Matmul
open X86.UserProcess X86Proofs.VM LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.Certificates.ChatCode.Local

set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

private theorem b0 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b0 π) := by
  chat_block_local Fn.matmul.b0

private theorem b1 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b1 π) := by
  chat_block_local Fn.matmul.b1

private theorem b2 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b2 π) := by
  chat_block_local Fn.matmul.b2

private theorem b3 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b3 π) := by
  chat_block_local Fn.matmul.b3

private theorem b4 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b4 π) := by
  chat_block_local Fn.matmul.b4

private theorem b5 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b5 π) := by
  chat_block_local Fn.matmul.b5

private theorem b6 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b6 π) := by
  chat_block_local Fn.matmul.b6

private theorem b7 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b7 π) := by
  chat_block_local Fn.matmul.b7

private theorem b8 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b8 π) := by
  chat_block_local Fn.matmul.b8

private theorem b9 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b9 π) := by
  chat_block_local Fn.matmul.b9

private theorem b10 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b10 π) := by
  chat_block_local Fn.matmul.b10

private theorem b11 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b11 π) := by
  chat_block_local Fn.matmul.b11

private theorem b12 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b12 π) := by
  chat_block_local Fn.matmul.b12

private theorem b13 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b13 π) := by
  chat_block_local Fn.matmul.b13

private theorem b14 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b14 π) := by
  chat_block_local Fn.matmul.b14

private theorem b15 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b15 π) := by
  chat_block_local Fn.matmul.b15

private theorem b16 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b16 π) := by
  chat_block_local Fn.matmul.b16

private theorem b17 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b17 π) := by
  chat_block_local Fn.matmul.b17

private theorem b18 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b18 π) := by
  chat_block_local Fn.matmul.b18

private theorem b19 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b19 π) := by
  chat_block_local Fn.matmul.b19

private theorem b20 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b20 π) := by
  chat_block_local Fn.matmul.b20

private theorem b21 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b21 π) := by
  chat_block_local Fn.matmul.b21

private theorem b22 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b22 π) := by
  chat_block_local Fn.matmul.b22

private theorem b23 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b23 π) := by
  chat_block_local Fn.matmul.b23

private theorem b24 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b24 π) := by
  chat_block_local Fn.matmul.b24

private theorem b25 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b25 π) := by
  chat_block_local Fn.matmul.b25

private theorem b26 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b26 π) := by
  chat_block_local Fn.matmul.b26

private theorem b27 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b27 π) := by
  chat_block_local Fn.matmul.b27

private theorem b28 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.matmul.b28 π) := by
  chat_block_local Fn.matmul.b28

theorem blocks : ∀ b body, (Fn.matmul.ir place_matmul).blocks b = some body → ExpiryLocal code body :=
  (expiryLocal_table_node _ _ _ _ (b0 _ _) (expiryLocal_table_node _ _ _ _ (b1 _ _) (expiryLocal_table_node _ _ _ _ (b3 _ _) (expiryLocal_table_node _ _ _ _ (b7 _ _) (expiryLocal_table_node _ _ _ _ (b15 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_node _ _ _ _ (b23 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))) (expiryLocal_table_node _ _ _ _ (b11 _ _) (expiryLocal_table_node _ _ _ _ (b19 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_node _ _ _ _ (b27 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))) (expiryLocal_table_node _ _ _ _ (b5 _ _) (expiryLocal_table_node _ _ _ _ (b9 _ _) (expiryLocal_table_node _ _ _ _ (b17 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_node _ _ _ _ (b25 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))) (expiryLocal_table_node _ _ _ _ (b13 _ _) (expiryLocal_table_node _ _ _ _ (b21 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_nil _)))) (expiryLocal_table_node _ _ _ _ (b2 _ _) (expiryLocal_table_node _ _ _ _ (b4 _ _) (expiryLocal_table_node _ _ _ _ (b8 _ _) (expiryLocal_table_node _ _ _ _ (b16 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_node _ _ _ _ (b24 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))) (expiryLocal_table_node _ _ _ _ (b12 _ _) (expiryLocal_table_node _ _ _ _ (b20 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_node _ _ _ _ (b28 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))) (expiryLocal_table_node _ _ _ _ (b6 _ _) (expiryLocal_table_node _ _ _ _ (b10 _ _) (expiryLocal_table_node _ _ _ _ (b18 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_node _ _ _ _ (b26 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))) (expiryLocal_table_node _ _ _ _ (b14 _ _) (expiryLocal_table_node _ _ _ _ (b22 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_nil _)))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Matmul
