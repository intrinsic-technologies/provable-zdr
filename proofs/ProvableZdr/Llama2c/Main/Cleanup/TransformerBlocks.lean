import ProvableZdr.Llama2c.Free.Prefix
import ProvableZdr.Mallocng.ScratchDepth.Interior.LocalFast

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open LinuxUserProofs.VM ProvableZdr.Llama2c.Free

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

/-- The lifted blocks of both destructors commute with timer expiry, including
    the conditional close, unmap, and tail calls. -/
theorem localBlock (k : Owner) {i : Nat} (small : i < 16) : ExpiryLocal Img.code (k.body i) := by
  have index : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 := by omega
  cases k with
  | state =>
    rcases index with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change ExpiryLocal Img.code (Img.Fn.free_run_state.b0 _)
      local_instructions Img.Fn.free_run_state.b0
    · change ExpiryLocal Img.code (Img.Fn.free_run_state.b1 _)
      local_instructions Img.Fn.free_run_state.b1
    · change ExpiryLocal Img.code (Img.Fn.free_run_state.b2 _)
      local_instructions Img.Fn.free_run_state.b2
    · change ExpiryLocal Img.code (Img.Fn.free_run_state.b3 _)
      local_instructions Img.Fn.free_run_state.b3
    · change ExpiryLocal Img.code (Img.Fn.free_run_state.b4 _)
      local_instructions Img.Fn.free_run_state.b4
    · change ExpiryLocal Img.code (Img.Fn.free_run_state.b5 _)
      local_instructions Img.Fn.free_run_state.b5
    · change ExpiryLocal Img.code (Img.Fn.free_run_state.b6 _)
      local_instructions Img.Fn.free_run_state.b6
    · change ExpiryLocal Img.code (Img.Fn.free_run_state.b7 _)
      local_instructions Img.Fn.free_run_state.b7
    · change ExpiryLocal Img.code (Img.Fn.free_run_state.b8 _)
      local_instructions Img.Fn.free_run_state.b8
    · change ExpiryLocal Img.code (Img.Fn.free_run_state.b9 _)
      local_instructions Img.Fn.free_run_state.b9
    · change ExpiryLocal Img.code (Img.Fn.free_run_state.b10 _)
      local_instructions Img.Fn.free_run_state.b10
    · change ExpiryLocal Img.code (Img.Fn.free_run_state.b11 _)
      local_instructions Img.Fn.free_run_state.b11
    · change ExpiryLocal Img.code (Img.Fn.free_run_state.b12 _)
      local_instructions Img.Fn.free_run_state.b12
    · change ExpiryLocal Img.code (Img.Fn.free_run_state.b13 _)
      local_instructions Img.Fn.free_run_state.b13
    · change ExpiryLocal Img.code (Img.Fn.free_run_state.b14 _)
      local_instructions Img.Fn.free_run_state.b14
    · change ExpiryLocal Img.code (Img.Fn.free_run_state.b15 _)
      local_instructions Img.Fn.free_run_state.b15
  | transformer =>
    rcases index with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change ExpiryLocal Img.code (Img.Fn.free_transformer.b0 _)
      local_instructions Img.Fn.free_transformer.b0
    · change ExpiryLocal Img.code (Img.Fn.free_transformer.b1 _)
      local_instructions Img.Fn.free_transformer.b1
    · change ExpiryLocal Img.code (Img.Fn.free_transformer.b2 _)
      local_instructions Img.Fn.free_transformer.b2
    · change ExpiryLocal Img.code (Img.Fn.free_transformer.b3 _)
      local_instructions Img.Fn.free_transformer.b3
    · change ExpiryLocal Img.code (Img.Fn.free_transformer.b4 _)
      local_instructions Img.Fn.free_transformer.b4
    · change ExpiryLocal Img.code (Img.Fn.free_transformer.b5 _)
      local_instructions Img.Fn.free_transformer.b5
    · change ExpiryLocal Img.code (Img.Fn.free_transformer.b6 _)
      local_instructions Img.Fn.free_transformer.b6
    · change ExpiryLocal Img.code (Img.Fn.free_transformer.b7 _)
      local_instructions Img.Fn.free_transformer.b7
    · change ExpiryLocal Img.code (Img.Fn.free_transformer.b8 _)
      local_instructions Img.Fn.free_transformer.b8
    · change ExpiryLocal Img.code (Img.Fn.free_transformer.b9 _)
      local_instructions Img.Fn.free_transformer.b9
    · change ExpiryLocal Img.code (Img.Fn.free_transformer.b10 _)
      local_instructions Img.Fn.free_transformer.b10
    · change ExpiryLocal Img.code (Img.Fn.free_transformer.b11 _)
      local_instructions Img.Fn.free_transformer.b11
    · change ExpiryLocal Img.code (Img.Fn.free_transformer.b12 _)
      local_instructions Img.Fn.free_transformer.b12
    · change ExpiryLocal Img.code (Img.Fn.free_transformer.b13 _)
      local_instructions Img.Fn.free_transformer.b13
    · change ExpiryLocal Img.code (Img.Fn.free_transformer.b14 _)
      local_instructions Img.Fn.free_transformer.b14
    · change ExpiryLocal Img.code (Img.Fn.free_transformer.b15 _)
      local_instructions Img.Fn.free_transformer.b15

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
