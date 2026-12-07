import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Sincosf
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Sincosf

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Sincosf
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.sincosf.ir place_sincosf).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.sincosf.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.sincosf.ir place_sincosf) b := by
  have inside : b < 49 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.sincosf.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.sincosf.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 49, (4,4) ∈ entryMap (Fn.sincosf.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `sincosf` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "sincosf" := by
  chat_register_symbol "sincosf" Fn.sincosf.fn place_sincosf Fn.sincosf.instrs_from0 Fn.sincosf.blocks_past Fn.sincosf.instrs_b0
    Tables.Sincosf.checked, Locality.Sincosf.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Sincosf
