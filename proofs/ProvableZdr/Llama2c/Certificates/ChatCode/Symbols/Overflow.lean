import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Overflow
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Overflow

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Overflow
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__overflow.ir place___overflow).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__overflow.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__overflow.ir place___overflow) b := by
  have inside : b < 12 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__overflow.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__overflow.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 12, (4,4) ∈ entryMap (Fn.__overflow.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__overflow` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "__overflow" := by
  chat_register_symbol "__overflow" Fn.__overflow.fn place___overflow Fn.__overflow.instrs_from0 Fn.__overflow.blocks_past Fn.__overflow.instrs_b0
    Tables.Overflow.checked, Locality.Overflow.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Overflow
