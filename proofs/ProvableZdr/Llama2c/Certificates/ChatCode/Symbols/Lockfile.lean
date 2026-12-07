import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Lockfile
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalFlush

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Lockfile
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__lockfile.ir place___lockfile).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__lockfile.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__lockfile.ir place___lockfile) b := by
  have inside : b < 15 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__lockfile.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__lockfile.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 15, (4,4) ∈ entryMap (Fn.__lockfile.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__lockfile` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "__lockfile" := by
  chat_register_symbol "__lockfile" Fn.__lockfile.fn place___lockfile Fn.__lockfile.instrs_from0 Fn.__lockfile.blocks_past Fn.__lockfile.instrs_b0
    Tables.Lockfile.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.__lockfile.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Lockfile
