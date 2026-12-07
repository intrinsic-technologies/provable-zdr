import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Vsscanf
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Vsscanf

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Vsscanf
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.vsscanf.ir place_vsscanf).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.vsscanf.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.vsscanf.ir place_vsscanf) b := by
  have inside : b < 4 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.vsscanf.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.vsscanf.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 4, (4,4) ∈ entryMap (Fn.vsscanf.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `vsscanf` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "vsscanf" := by
  chat_register_symbol "vsscanf" Fn.vsscanf.fn place_vsscanf Fn.vsscanf.instrs_from0 Fn.vsscanf.blocks_past Fn.vsscanf.instrs_b0
    Tables.Vsscanf.checked, Locality.Vsscanf.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Vsscanf
