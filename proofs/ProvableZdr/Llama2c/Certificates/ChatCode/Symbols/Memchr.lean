import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Memchr
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalWrite

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Memchr
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.memchr.ir place_memchr).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.memchr.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.memchr.ir place_memchr) b := by
  have inside : b < 24 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.memchr.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.memchr.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 24, (4,4) ∈ entryMap (Fn.memchr.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `memchr` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "memchr" := by
  chat_register_symbol "memchr" Fn.memchr.fn place_memchr Fn.memchr.instrs_from0 Fn.memchr.blocks_past Fn.memchr.instrs_b0
    Tables.Memchr.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.memchr.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Memchr
