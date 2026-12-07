import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.MathOflowf
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.MathOflowf

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.MathOflowf
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__math_oflowf.ir place___math_oflowf).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__math_oflowf.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__math_oflowf.ir place___math_oflowf) b := by
  have inside : b < 1 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__math_oflowf.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__math_oflowf.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 1, (4,4) ∈ entryMap (Fn.__math_oflowf.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__math_oflowf` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "__math_oflowf" := by
  chat_register_symbol "__math_oflowf" Fn.__math_oflowf.fn place___math_oflowf Fn.__math_oflowf.instrs_from0 Fn.__math_oflowf.blocks_past Fn.__math_oflowf.instrs_b0
    Tables.MathOflowf.checked, Locality.MathOflowf.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.MathOflowf
