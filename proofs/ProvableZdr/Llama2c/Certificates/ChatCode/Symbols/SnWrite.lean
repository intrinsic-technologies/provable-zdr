import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.SnWrite
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalWrite

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.SnWrite
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.sn_write.ir place_sn_write).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.sn_write.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.sn_write.ir place_sn_write) b := by
  have inside : b < 8 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.sn_write.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.sn_write.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 8, (4,4) ∈ entryMap (Fn.sn_write.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `sn_write` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "sn_write" := by
  chat_register_symbol "sn_write" Fn.sn_write.fn place_sn_write Fn.sn_write.instrs_from0 Fn.sn_write.blocks_past Fn.sn_write.instrs_b0
    Tables.SnWrite.checked, ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality.sn_write.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.SnWrite
