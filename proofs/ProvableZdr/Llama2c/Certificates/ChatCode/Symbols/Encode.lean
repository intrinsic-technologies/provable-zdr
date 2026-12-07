import ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Encode
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Encode

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Encode
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private theorem entriesLive (b : Nat) (present : ((Fn.encode.ir place_encode).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.encode.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlockExt (Fn.encode.ir place_encode) b := by
  have inside : b < 55 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.encode.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.encode.funcInstrs code (fun _ h => h)).block b body found).entry]
  exact live_or_dead_of_list (n := 55) (blocks := [54])
    (by kernel_rfl) (by decide +kernel) inside

/-- The linked `encode` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegisteredExt "encode" := by
  chat_register_symbol_ext "encode" Fn.encode.fn place_encode Fn.encode.instrs_from0 Fn.encode.blocks_past Fn.encode.instrs_b0
    Tables.Encode.checked, Locality.Encode.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Encode
