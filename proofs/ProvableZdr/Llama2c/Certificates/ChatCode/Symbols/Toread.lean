import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Toread
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalRead

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Toread
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__toread.ir place___toread).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__toread.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__toread.ir place___toread) b := by
  have inside : b < 6 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__toread.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__toread.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 6, (4,4) ∈ entryMap (Fn.__toread.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__toread` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "__toread" := by
  chat_register_symbol "__toread" Fn.__toread.fn place___toread Fn.__toread.instrs_from0 Fn.__toread.blocks_past Fn.__toread.instrs_b0
    Tables.Toread.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.__toread.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Toread
