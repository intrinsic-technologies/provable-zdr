import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Lctrans
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Lctrans

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Lctrans
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__lctrans.ir place___lctrans).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__lctrans.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__lctrans.ir place___lctrans) b := by
  have inside : b < 1 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__lctrans.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__lctrans.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 1, (4,4) ∈ entryMap (Fn.__lctrans.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__lctrans` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "__lctrans" := by
  chat_register_symbol "__lctrans" Fn.__lctrans.fn place___lctrans Fn.__lctrans.instrs_from0 Fn.__lctrans.blocks_past Fn.__lctrans.instrs_b0
    Tables.Lctrans.checked, Locality.Lctrans.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Lctrans
