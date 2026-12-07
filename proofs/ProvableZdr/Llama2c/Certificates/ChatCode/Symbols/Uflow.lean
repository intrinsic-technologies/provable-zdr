import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Uflow
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Uflow

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Uflow
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__uflow.ir place___uflow).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__uflow.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__uflow.ir place___uflow) b := by
  have inside : b < 7 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__uflow.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__uflow.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 7, (4,4) ∈ entryMap (Fn.__uflow.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__uflow` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "__uflow" := by
  chat_register_symbol "__uflow" Fn.__uflow.fn place___uflow Fn.__uflow.instrs_from0 Fn.__uflow.blocks_past Fn.__uflow.instrs_b0
    Tables.Uflow.checked, Locality.Uflow.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Uflow
