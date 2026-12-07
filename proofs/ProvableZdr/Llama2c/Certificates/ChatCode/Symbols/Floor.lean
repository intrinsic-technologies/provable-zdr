import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Floor
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Floor

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Floor
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.floor.ir place_floor).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.floor.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.floor.ir place_floor) b := by
  have inside : b < 10 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.floor.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.floor.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 10, (4,4) ∈ entryMap (Fn.floor.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `floor` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "floor" := by
  chat_register_symbol "floor" Fn.floor.fn place_floor Fn.floor.instrs_from0 Fn.floor.blocks_past Fn.floor.instrs_b0
    Tables.Floor.checked, Locality.Floor.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Floor
