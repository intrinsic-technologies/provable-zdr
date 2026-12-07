import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Shlim
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Shlim

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Shlim
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__shlim.ir place___shlim).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__shlim.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__shlim.ir place___shlim) b := by
  have inside : b < 3 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__shlim.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__shlim.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 3, (4,4) ∈ entryMap (Fn.__shlim.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__shlim` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "__shlim" := by
  chat_register_symbol "__shlim" Fn.__shlim.fn place___shlim Fn.__shlim.instrs_from0 Fn.__shlim.blocks_past Fn.__shlim.instrs_b0
    Tables.Shlim.checked, Locality.Shlim.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Shlim
