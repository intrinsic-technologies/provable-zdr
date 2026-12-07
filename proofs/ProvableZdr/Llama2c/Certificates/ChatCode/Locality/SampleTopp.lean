import ProvableZdr.Llama2c.Certificates.ChatCode.Local
import ProvableZdr.Llama2c.Img.Fn.sample_topp

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Locality.SampleTopp
open X86.UserProcess X86Proofs.VM LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.Certificates.ChatCode.Local

set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

private theorem b0 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.sample_topp.b0 π) := by
  chat_block_local Fn.sample_topp.b0

private theorem b1 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.sample_topp.b1 π) := by
  chat_block_local Fn.sample_topp.b1

private theorem b2 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.sample_topp.b2 π) := by
  chat_block_local Fn.sample_topp.b2

private theorem b3 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.sample_topp.b3 π) := by
  chat_block_local Fn.sample_topp.b3

private theorem b4 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.sample_topp.b4 π) := by
  chat_block_local Fn.sample_topp.b4

private theorem b5 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.sample_topp.b5 π) := by
  chat_block_local Fn.sample_topp.b5

private theorem b6 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.sample_topp.b6 π) := by
  chat_block_local Fn.sample_topp.b6

private theorem b7 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.sample_topp.b7 π) := by
  chat_block_local Fn.sample_topp.b7

private theorem b8 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.sample_topp.b8 π) := by
  chat_block_local Fn.sample_topp.b8

private theorem b9 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.sample_topp.b9 π) := by
  chat_block_local Fn.sample_topp.b9

private theorem b10 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.sample_topp.b10 π) := by
  chat_block_local Fn.sample_topp.b10

private theorem b11 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.sample_topp.b11 π) := by
  chat_block_local Fn.sample_topp.b11

private theorem b12 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.sample_topp.b12 π) := by
  chat_block_local Fn.sample_topp.b12

private theorem b13 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.sample_topp.b13 π) := by
  chat_block_local Fn.sample_topp.b13

private theorem b14 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.sample_topp.b14 π) := by
  chat_block_local Fn.sample_topp.b14

private theorem b15 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.sample_topp.b15 π) := by
  chat_block_local Fn.sample_topp.b15

private theorem b16 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.sample_topp.b16 π) := by
  chat_block_local Fn.sample_topp.b16

private theorem b17 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.sample_topp.b17 π) := by
  chat_block_local Fn.sample_topp.b17

private theorem b18 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.sample_topp.b18 π) := by
  chat_block_local Fn.sample_topp.b18

private theorem b19 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.sample_topp.b19 π) := by
  chat_block_local Fn.sample_topp.b19

private theorem b20 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.sample_topp.b20 π) := by
  chat_block_local Fn.sample_topp.b20

theorem blocks : ∀ b body, (Fn.sample_topp.ir place_sample_topp).blocks b = some body → ExpiryLocal code body :=
  (expiryLocal_table_node _ _ _ _ (b0 _ _) (expiryLocal_table_node _ _ _ _ (b1 _ _) (expiryLocal_table_node _ _ _ _ (b3 _ _) (expiryLocal_table_node _ _ _ _ (b7 _ _) (expiryLocal_table_node _ _ _ _ (b15 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_nil _)) (expiryLocal_table_node _ _ _ _ (b11 _ _) (expiryLocal_table_node _ _ _ _ (b19 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_nil _))) (expiryLocal_table_node _ _ _ _ (b5 _ _) (expiryLocal_table_node _ _ _ _ (b9 _ _) (expiryLocal_table_node _ _ _ _ (b17 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_nil _)) (expiryLocal_table_node _ _ _ _ (b13 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))) (expiryLocal_table_node _ _ _ _ (b2 _ _) (expiryLocal_table_node _ _ _ _ (b4 _ _) (expiryLocal_table_node _ _ _ _ (b8 _ _) (expiryLocal_table_node _ _ _ _ (b16 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_nil _)) (expiryLocal_table_node _ _ _ _ (b12 _ _) (expiryLocal_table_node _ _ _ _ (b20 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_nil _))) (expiryLocal_table_node _ _ _ _ (b6 _ _) (expiryLocal_table_node _ _ _ _ (b10 _ _) (expiryLocal_table_node _ _ _ _ (b18 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_nil _)) (expiryLocal_table_node _ _ _ _ (b14 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Locality.SampleTopp
