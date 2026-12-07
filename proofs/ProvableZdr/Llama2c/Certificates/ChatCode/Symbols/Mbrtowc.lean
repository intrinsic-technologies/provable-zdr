import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Mbrtowc
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Mbrtowc

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Mbrtowc
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.mbrtowc.ir place_mbrtowc).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.mbrtowc.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.mbrtowc.ir place_mbrtowc) b := by
  have inside : b < 23 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.mbrtowc.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.mbrtowc.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 23, (4,4) ∈ entryMap (Fn.mbrtowc.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `mbrtowc` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "mbrtowc" := by
  chat_register_symbol "mbrtowc" Fn.mbrtowc.fn place_mbrtowc Fn.mbrtowc.instrs_from0 Fn.mbrtowc.blocks_past Fn.mbrtowc.instrs_b0
    Tables.Mbrtowc.checked, Locality.Mbrtowc.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Mbrtowc
