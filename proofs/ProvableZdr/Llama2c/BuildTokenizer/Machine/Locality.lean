import ProvableZdr.Mallocng.ScratchDepth.Interior.LocalFast
import ProvableZdr.Llama2c.Img.Fn.build_tokenizer
import ProvableZdr.Llama2c.Img.Link

/-! Timer-expiry locality of every `build_tokenizer` block, for the row's
site-local spans (entry, tables, fopen/fread setup, the record loop and fclose). -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine.Locality
open X86.UserProcess X86Proofs.VM LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Mallocng.ScratchDepth.Interior

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem b0 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b0 π) := by
  local_instructions Fn.build_tokenizer.b0

theorem b1 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b1 π) := by
  local_instructions Fn.build_tokenizer.b1

theorem b2 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b2 π) := by
  local_instructions Fn.build_tokenizer.b2

theorem b3 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b3 π) := by
  local_instructions Fn.build_tokenizer.b3

theorem b4 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b4 π) := by
  local_instructions Fn.build_tokenizer.b4

theorem b5 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b5 π) := by
  local_instructions Fn.build_tokenizer.b5

theorem b6 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b6 π) := by
  local_instructions Fn.build_tokenizer.b6

theorem b7 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b7 π) := by
  local_instructions Fn.build_tokenizer.b7

theorem b8 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b8 π) := by
  local_instructions Fn.build_tokenizer.b8

theorem b9 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b9 π) := by
  local_instructions Fn.build_tokenizer.b9

theorem b10 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b10 π) := by
  local_instructions Fn.build_tokenizer.b10

theorem b11 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b11 π) := by
  local_instructions Fn.build_tokenizer.b11

theorem b12 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b12 π) := by
  local_instructions Fn.build_tokenizer.b12

theorem b13 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b13 π) := by
  local_instructions Fn.build_tokenizer.b13

theorem b14 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b14 π) := by
  local_instructions Fn.build_tokenizer.b14

theorem b15 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b15 π) := by
  local_instructions Fn.build_tokenizer.b15

theorem b16 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b16 π) := by
  local_instructions Fn.build_tokenizer.b16

theorem b17 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b17 π) := by
  local_instructions Fn.build_tokenizer.b17

theorem b18 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b18 π) := by
  local_instructions Fn.build_tokenizer.b18

theorem b19 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b19 π) := by
  local_instructions Fn.build_tokenizer.b19

theorem b20 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b20 π) := by
  local_instructions Fn.build_tokenizer.b20

theorem b21 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b21 π) := by
  local_instructions Fn.build_tokenizer.b21

theorem b22 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b22 π) := by
  local_instructions Fn.build_tokenizer.b22

theorem b23 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b23 π) := by
  local_instructions Fn.build_tokenizer.b23

theorem b24 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b24 π) := by
  local_instructions Fn.build_tokenizer.b24

theorem b25 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b25 π) := by
  local_instructions Fn.build_tokenizer.b25

theorem b26 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.build_tokenizer.b26 π) := by
  local_instructions Fn.build_tokenizer.b26

end ProvableZdr.Llama2c.BuildTokenizer.Machine.Locality
