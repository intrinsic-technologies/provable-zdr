import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Lseek
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalSeek

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Lseek
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__lseek.ir place___lseek).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__lseek.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__lseek.ir place___lseek) b := by
  have inside : b < 3 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__lseek.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__lseek.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 3, (4,4) ∈ entryMap (Fn.__lseek.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__lseek` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "__lseek" := by
  chat_register_symbol "__lseek" Fn.__lseek.fn place___lseek Fn.__lseek.instrs_from0 Fn.__lseek.blocks_past Fn.__lseek.instrs_b0
    Tables.Lseek.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.__lseek.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Lseek
