import ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.PadPart0
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.PadPart0

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.PadPart0
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private theorem entriesLive (b : Nat) (present : ((Fn.pad_part_0.ir place_pad_part_0).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.pad_part_0.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlockExt (Fn.pad_part_0.ir place_pad_part_0) b := by
  have inside : b < 11 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.pad_part_0.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.pad_part_0.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 11, (4,4) ∈ entryMap (Fn.pad_part_0.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `pad.part.0` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegisteredExt "pad.part.0" := by
  chat_register_symbol_ext "pad.part.0" Fn.pad_part_0.fn place_pad_part_0 Fn.pad_part_0.instrs_from0 Fn.pad_part_0.blocks_past Fn.pad_part_0.instrs_b0
    Tables.PadPart0.checked, Locality.PadPart0.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.PadPart0
