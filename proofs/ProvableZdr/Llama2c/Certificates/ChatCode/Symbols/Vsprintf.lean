import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Vsprintf
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Vsprintf

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Vsprintf
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.vsprintf.ir place_vsprintf).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.vsprintf.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.vsprintf.ir place_vsprintf) b := by
  have inside : b < 1 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.vsprintf.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.vsprintf.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 1, (4,4) ∈ entryMap (Fn.vsprintf.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `vsprintf` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "vsprintf" := by
  chat_register_symbol "vsprintf" Fn.vsprintf.fn place_vsprintf Fn.vsprintf.instrs_from0 Fn.vsprintf.blocks_past Fn.vsprintf.instrs_b0
    Tables.Vsprintf.checked, Locality.Vsprintf.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Vsprintf
