import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Intscan
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Intscan

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Intscan
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__intscan.ir place___intscan).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__intscan.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__intscan.ir place___intscan) b := by
  have inside : b < 126 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__intscan.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__intscan.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 126, (4,4) ∈ entryMap (Fn.__intscan.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__intscan` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "__intscan" := by
  chat_register_symbol "__intscan" Fn.__intscan.fn place___intscan Fn.__intscan.instrs_from0 Fn.__intscan.blocks_past Fn.__intscan.instrs_b0
    Tables.Intscan.checked, Locality.Intscan.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Intscan
