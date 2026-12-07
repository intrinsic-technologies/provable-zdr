import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.SamplePart0
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.SamplePart0

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.SamplePart0
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.sample_part_0.ir place_sample_part_0).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.sample_part_0.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.sample_part_0.ir place_sample_part_0) b := by
  have inside : b < 43 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.sample_part_0.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.sample_part_0.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 43, (4,4) ∈ entryMap (Fn.sample_part_0.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `sample.part.0` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "sample.part.0" := by
  chat_register_symbol "sample.part.0" Fn.sample_part_0.fn place_sample_part_0 Fn.sample_part_0.instrs_from0 Fn.sample_part_0.blocks_past Fn.sample_part_0.instrs_b0
    Tables.SamplePart0.checked, Locality.SamplePart0.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.SamplePart0
