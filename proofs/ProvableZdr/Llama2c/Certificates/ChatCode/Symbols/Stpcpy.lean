import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Stpcpy
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Stpcpy

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Stpcpy
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__stpcpy.ir place___stpcpy).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__stpcpy.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__stpcpy.ir place___stpcpy) b := by
  have inside : b < 11 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__stpcpy.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__stpcpy.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 11, (4,4) ∈ entryMap (Fn.__stpcpy.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__stpcpy` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "__stpcpy" := by
  chat_register_symbol "__stpcpy" Fn.__stpcpy.fn place___stpcpy Fn.__stpcpy.instrs_from0 Fn.__stpcpy.blocks_past Fn.__stpcpy.instrs_b0
    Tables.Stpcpy.checked, Locality.Stpcpy.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Stpcpy
