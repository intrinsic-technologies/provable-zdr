import ProvableZdr.Llama2c.Certificates.ChatCode.Local
import ProvableZdr.Llama2c.Img.Fn.vfprintf

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Vfprintf
open X86.UserProcess X86Proofs.VM LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.Certificates.ChatCode.Local

set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

private theorem b0 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b0 π) := by
  chat_block_local Fn.vfprintf.b0

private theorem b1 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b1 π) := by
  chat_block_local Fn.vfprintf.b1

private theorem b2 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b2 π) := by
  chat_block_local Fn.vfprintf.b2

private theorem b3 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b3 π) := by
  chat_block_local Fn.vfprintf.b3

private theorem b4 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b4 π) := by
  chat_block_local Fn.vfprintf.b4

private theorem b5 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b5 π) := by
  chat_block_local Fn.vfprintf.b5

private theorem b6 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b6 π) := by
  chat_block_local Fn.vfprintf.b6

private theorem b7 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b7 π) := by
  chat_block_local Fn.vfprintf.b7

private theorem b8 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b8 π) := by
  chat_block_local Fn.vfprintf.b8

private theorem b9 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b9 π) := by
  chat_block_local Fn.vfprintf.b9

private theorem b10 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b10 π) := by
  chat_block_local Fn.vfprintf.b10

private theorem b11 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b11 π) := by
  chat_block_local Fn.vfprintf.b11

private theorem b12 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b12 π) := by
  chat_block_local Fn.vfprintf.b12

private theorem b13 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b13 π) := by
  chat_block_local Fn.vfprintf.b13

private theorem b14 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b14 π) := by
  chat_block_local Fn.vfprintf.b14

private theorem b15 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b15 π) := by
  chat_block_local Fn.vfprintf.b15

private theorem b16 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b16 π) := by
  chat_block_local Fn.vfprintf.b16

private theorem b17 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b17 π) := by
  chat_block_local Fn.vfprintf.b17

private theorem b18 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b18 π) := by
  chat_block_local Fn.vfprintf.b18

private theorem b19 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b19 π) := by
  chat_block_local Fn.vfprintf.b19

private theorem b20 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b20 π) := by
  chat_block_local Fn.vfprintf.b20

private theorem b21 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b21 π) := by
  chat_block_local Fn.vfprintf.b21

private theorem b22 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b22 π) := by
  chat_block_local Fn.vfprintf.b22

private theorem b23 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b23 π) := by
  chat_block_local Fn.vfprintf.b23

private theorem b24 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b24 π) := by
  chat_block_local Fn.vfprintf.b24

private theorem b25 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b25 π) := by
  chat_block_local Fn.vfprintf.b25

private theorem b26 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.vfprintf.b26 π) := by
  chat_block_local Fn.vfprintf.b26

theorem blocks : ∀ b body, (Fn.vfprintf.ir place_vfprintf).blocks b = some body → ExpiryLocal code body :=
  (expiryLocal_table_node _ _ _ _ (b0 _ _) (expiryLocal_table_node _ _ _ _ (b1 _ _) (expiryLocal_table_node _ _ _ _ (b3 _ _) (expiryLocal_table_node _ _ _ _ (b7 _ _) (expiryLocal_table_node _ _ _ _ (b15 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_node _ _ _ _ (b23 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))) (expiryLocal_table_node _ _ _ _ (b11 _ _) (expiryLocal_table_node _ _ _ _ (b19 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_nil _))) (expiryLocal_table_node _ _ _ _ (b5 _ _) (expiryLocal_table_node _ _ _ _ (b9 _ _) (expiryLocal_table_node _ _ _ _ (b17 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_node _ _ _ _ (b25 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))) (expiryLocal_table_node _ _ _ _ (b13 _ _) (expiryLocal_table_node _ _ _ _ (b21 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_nil _)))) (expiryLocal_table_node _ _ _ _ (b2 _ _) (expiryLocal_table_node _ _ _ _ (b4 _ _) (expiryLocal_table_node _ _ _ _ (b8 _ _) (expiryLocal_table_node _ _ _ _ (b16 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_node _ _ _ _ (b24 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))) (expiryLocal_table_node _ _ _ _ (b12 _ _) (expiryLocal_table_node _ _ _ _ (b20 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_nil _))) (expiryLocal_table_node _ _ _ _ (b6 _ _) (expiryLocal_table_node _ _ _ _ (b10 _ _) (expiryLocal_table_node _ _ _ _ (b18 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_node _ _ _ _ (b26 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))) (expiryLocal_table_node _ _ _ _ (b14 _ _) (expiryLocal_table_node _ _ _ _ (b22 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_nil _)))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Vfprintf
