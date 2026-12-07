import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Scanexp
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Scanexp

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Scanexp
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.scanexp.ir place_scanexp).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.scanexp.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.scanexp.ir place_scanexp) b := by
  have inside : b < 46 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.scanexp.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.scanexp.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 46, (4,4) ∈ entryMap (Fn.scanexp.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `scanexp` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "scanexp" := by
  chat_register_symbol "scanexp" Fn.scanexp.fn place_scanexp Fn.scanexp.instrs_from0 Fn.scanexp.blocks_past Fn.scanexp.instrs_b0
    Tables.Scanexp.checked, Locality.Scanexp.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Scanexp
