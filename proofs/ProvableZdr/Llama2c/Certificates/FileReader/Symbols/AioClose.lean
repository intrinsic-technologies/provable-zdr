import ProvableZdr.Llama2c.Certificates.FileReader.Register
import ProvableZdr.Llama2c.Certificates.FileReader.Tables.AioClose
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalClose

namespace ProvableZdr.Llama2c.Certificates.FileReader.Symbols.AioClose
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio.Interior ProvableZdr.Llama2c.Certificates.FileReader.Closure ProvableZdr.Llama2c.Certificates.FileReader.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.ir place___aio_close).blocks b).isSome = true) :
    (4,4) ∈ ((LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.funcInstrs place___aio_close ctx below___aio_close code placed___aio_close).instrs b).map ∨ DeadBlock (LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.ir place___aio_close) b := by
  have inside : b < 1 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body, found⟩ := Option.isSome_iff_exists.mp present
  rw [((LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.funcInstrs place___aio_close ctx below___aio_close code placed___aio_close).block b body found).entry]
  have finite : ∀ i : Fin 1, (4,4) ∈ entryMap (LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.live i.val) := by decide +kernel
  exact .inl (finite ⟨b, inside⟩)

/-- The linked `__aio_close` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : RegisteredFor fileDepth fileMaxDepth fileMember "__aio_close" := by
  file_register_symbol "__aio_close" LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.fn place___aio_close (LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.instrs_from0 place___aio_close),
    LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.blocks_past LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.instrs_b0
    Tables.AioClose.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.__aio_close.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.FileReader.Symbols.AioClose
