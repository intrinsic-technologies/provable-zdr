import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Mbsinit
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Mbsinit

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Mbsinit
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.mbsinit.ir place_mbsinit).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.mbsinit.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.mbsinit.ir place_mbsinit) b := by
  have inside : b < 3 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.mbsinit.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.mbsinit.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 3, (4,4) ∈ entryMap (Fn.mbsinit.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `mbsinit` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "mbsinit" := by
  chat_register_symbol "mbsinit" Fn.mbsinit.fn place_mbsinit Fn.mbsinit.instrs_from0 Fn.mbsinit.blocks_past Fn.mbsinit.instrs_b0
    Tables.Mbsinit.checked, Locality.Mbsinit.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Mbsinit
