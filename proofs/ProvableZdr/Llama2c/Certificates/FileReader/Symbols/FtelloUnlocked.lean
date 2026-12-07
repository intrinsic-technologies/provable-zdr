import ProvableZdr.Llama2c.Certificates.FileReader.Register
import ProvableZdr.Llama2c.Certificates.FileReader.Tables.FtelloUnlocked
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalSeek

namespace ProvableZdr.Llama2c.Certificates.FileReader.Symbols.FtelloUnlocked
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio.Interior ProvableZdr.Llama2c.Certificates.FileReader.Closure ProvableZdr.Llama2c.Certificates.FileReader.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__ftello_unlocked.ir place___ftello_unlocked).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__ftello_unlocked.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__ftello_unlocked.ir place___ftello_unlocked) b := by
  have inside : b < 10 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__ftello_unlocked.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body, found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__ftello_unlocked.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 10, (4,4) ∈ entryMap (Fn.__ftello_unlocked.live i.val) := by decide +kernel
  exact .inl (finite ⟨b, inside⟩)

/-- The linked `__ftello_unlocked` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : RegisteredFor fileDepth fileMaxDepth fileMember "__ftello_unlocked" := by
  file_register_symbol "__ftello_unlocked" Fn.__ftello_unlocked.fn place___ftello_unlocked Fn.__ftello_unlocked.instrs_from0,
    Fn.__ftello_unlocked.blocks_past Fn.__ftello_unlocked.instrs_b0
    Tables.FtelloUnlocked.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.__ftello_unlocked.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.FileReader.Symbols.FtelloUnlocked
