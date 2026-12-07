import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.MathInvalidf
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.MathInvalidf

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.MathInvalidf
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__math_invalidf.ir place___math_invalidf).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__math_invalidf.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__math_invalidf.ir place___math_invalidf) b := by
  have inside : b < 1 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__math_invalidf.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__math_invalidf.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 1, (4,4) ∈ entryMap (Fn.__math_invalidf.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__math_invalidf` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "__math_invalidf" := by
  chat_register_symbol "__math_invalidf" Fn.__math_invalidf.fn place___math_invalidf Fn.__math_invalidf.instrs_from0 Fn.__math_invalidf.blocks_past Fn.__math_invalidf.instrs_b0
    Tables.MathInvalidf.checked, Locality.MathInvalidf.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.MathInvalidf
