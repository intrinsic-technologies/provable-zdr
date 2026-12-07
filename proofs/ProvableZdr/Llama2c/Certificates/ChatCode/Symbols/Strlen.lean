import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Strlen
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalReader

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Strlen
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.strlen.ir place_strlen).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.strlen.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.strlen.ir place_strlen) b := by
  have inside : b < 12 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.strlen.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.strlen.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 12, (4,4) ∈ entryMap (Fn.strlen.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `strlen` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "strlen" := by
  chat_register_symbol "strlen" Fn.strlen.fn place_strlen Fn.strlen.instrs_from0 Fn.strlen.blocks_past Fn.strlen.instrs_b0
    Tables.Strlen.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.strlen.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Strlen
