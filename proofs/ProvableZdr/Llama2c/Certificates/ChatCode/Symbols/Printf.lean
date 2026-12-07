import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Printf
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Printf

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Printf
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.printf.ir place_printf).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.printf.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.printf.ir place_printf) b := by
  have inside : b < 4 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.printf.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.printf.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 4, (4,4) ∈ entryMap (Fn.printf.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `printf` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "printf" := by
  chat_register_symbol "printf" Fn.printf.fn place_printf Fn.printf.instrs_from0 Fn.printf.blocks_past Fn.printf.instrs_b0
    Tables.Printf.checked, Locality.Printf.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Printf
