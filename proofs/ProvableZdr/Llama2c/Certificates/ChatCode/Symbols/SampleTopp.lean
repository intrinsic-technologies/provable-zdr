import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.SampleTopp
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.SampleTopp

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.SampleTopp
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.sample_topp.ir place_sample_topp).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.sample_topp.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.sample_topp.ir place_sample_topp) b := by
  have inside : b < 21 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.sample_topp.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.sample_topp.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 21, (4,4) ∈ entryMap (Fn.sample_topp.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `sample_topp` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "sample_topp" := by
  chat_register_symbol "sample_topp" Fn.sample_topp.fn place_sample_topp Fn.sample_topp.instrs_from0 Fn.sample_topp.blocks_past Fn.sample_topp.instrs_b0
    Tables.SampleTopp.checked, Locality.SampleTopp.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.SampleTopp
