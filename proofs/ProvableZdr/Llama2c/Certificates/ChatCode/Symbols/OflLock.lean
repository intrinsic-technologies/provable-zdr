import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.OflLock
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalClose

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.OflLock
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__ofl_lock.ir place___ofl_lock).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__ofl_lock.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__ofl_lock.ir place___ofl_lock) b := by
  have inside : b < 2 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__ofl_lock.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__ofl_lock.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 2, (4,4) ∈ entryMap (Fn.__ofl_lock.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__ofl_lock` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "__ofl_lock" := by
  chat_register_symbol "__ofl_lock" Fn.__ofl_lock.fn place___ofl_lock Fn.__ofl_lock.instrs_from0 Fn.__ofl_lock.blocks_past Fn.__ofl_lock.instrs_b0
    Tables.OflLock.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.__ofl_lock.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.OflLock
