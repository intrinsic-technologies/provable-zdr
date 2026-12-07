import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.RemPio2f
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.RemPio2f

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.RemPio2f
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__rem_pio2f.ir place___rem_pio2f).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__rem_pio2f.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__rem_pio2f.ir place___rem_pio2f) b := by
  have inside : b < 13 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__rem_pio2f.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__rem_pio2f.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 13, (4,4) ∈ entryMap (Fn.__rem_pio2f.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__rem_pio2f` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "__rem_pio2f" := by
  chat_register_symbol "__rem_pio2f" Fn.__rem_pio2f.fn place___rem_pio2f Fn.__rem_pio2f.instrs_from0 Fn.__rem_pio2f.blocks_past Fn.__rem_pio2f.instrs_b0
    Tables.RemPio2f.checked, Locality.RemPio2f.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.RemPio2f
