import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.StdioExit
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.StdioExit

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.StdioExit
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__stdio_exit.ir place___stdio_exit).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__stdio_exit.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__stdio_exit.ir place___stdio_exit) b := by
  have inside : b < 8 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__stdio_exit.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__stdio_exit.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 8, (4,4) ∈ entryMap (Fn.__stdio_exit.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__stdio_exit` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "__stdio_exit" := by
  chat_register_symbol "__stdio_exit" Fn.__stdio_exit.fn place___stdio_exit Fn.__stdio_exit.instrs_from0 Fn.__stdio_exit.blocks_past Fn.__stdio_exit.instrs_b0
    Tables.StdioExit.checked, Locality.StdioExit.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.StdioExit
