import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck
import ProvableZdr.Mallocng.ScratchDepth.Interior.LocalFast
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Sites

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
open X86.UserProcess X86Proofs.VM LinuxUserProofs.VM Img

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

certify_file_blocks free_tokenizer 7 as writes

private theorem body0 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.free_tokenizer.b0 π) := by
  local_instructions Fn.free_tokenizer.b0

private theorem body1 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.free_tokenizer.b1 π) := by
  local_instructions Fn.free_tokenizer.b1

private theorem body2 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.free_tokenizer.b2 π) := by
  local_instructions Fn.free_tokenizer.b2

private theorem body3 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.free_tokenizer.b3 π) := by
  local_instructions Fn.free_tokenizer.b3

private theorem body4 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.free_tokenizer.b4 π) := by
  local_instructions Fn.free_tokenizer.b4

private theorem body5 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.free_tokenizer.b5 π) := by
  local_instructions Fn.free_tokenizer.b5

private theorem body6 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.free_tokenizer.b6 π) := by
  local_instructions Fn.free_tokenizer.b6

/-- Schedules and accepted timer triggers can leave the thread at any
instruction of one of the seven linked blocks. -/
theorem localBlocks : ∀ b body, (Fn.free_tokenizer.ir place_free_tokenizer).blocks b = some body →
    ExpiryLocal code body :=
  expiryLocal_table_node _ _ _ _ (body0 _ _)
    (expiryLocal_table_node _ _ _ _ (body1 _ _)
      (expiryLocal_table_node _ _ _ _ (body3 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
      (expiryLocal_table_node _ _ _ _ (body5 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))
    (expiryLocal_table_node _ _ _ _ (body2 _ _)
      (expiryLocal_table_node _ _ _ _ (body4 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
      (expiryLocal_table_node _ _ _ _ (body6 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))

theorem decodes : Mallocng.ScratchDepth.Interior.Observe.table ⟨Fn.free_tokenizer.fn,place_free_tokenizer⟩ = true := by
  check_decodes

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
