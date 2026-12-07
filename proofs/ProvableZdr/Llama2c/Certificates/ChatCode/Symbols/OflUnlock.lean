import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.OflUnlock
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalClose

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.OflUnlock
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__ofl_unlock.ir place___ofl_unlock).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__ofl_unlock.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__ofl_unlock.ir place___ofl_unlock) b := by
  have inside : b < 1 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__ofl_unlock.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__ofl_unlock.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 1, (4,4) ∈ entryMap (Fn.__ofl_unlock.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__ofl_unlock` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "__ofl_unlock" := by
  chat_register_symbol "__ofl_unlock" Fn.__ofl_unlock.fn place___ofl_unlock Fn.__ofl_unlock.instrs_from0 Fn.__ofl_unlock.blocks_past Fn.__ofl_unlock.instrs_b0
    Tables.OflUnlock.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.__ofl_unlock.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.OflUnlock
