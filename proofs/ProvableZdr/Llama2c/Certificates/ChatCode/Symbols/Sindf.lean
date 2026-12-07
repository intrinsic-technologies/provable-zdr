import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Sindf
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Sindf

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Sindf
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__sindf.ir place___sindf).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__sindf.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__sindf.ir place___sindf) b := by
  have inside : b < 2 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__sindf.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__sindf.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 2, (4,4) ∈ entryMap (Fn.__sindf.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__sindf` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "__sindf" := by
  chat_register_symbol "__sindf" Fn.__sindf.fn place___sindf Fn.__sindf.instrs_from0 Fn.__sindf.blocks_past Fn.__sindf.instrs_b0
    Tables.Sindf.checked, Locality.Sindf.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Sindf
