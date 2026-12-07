import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.LibcExitFini
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.LibcExitFini

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.LibcExitFini
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__libc_exit_fini.ir place___libc_exit_fini).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__libc_exit_fini.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__libc_exit_fini.ir place___libc_exit_fini) b := by
  have inside : b < 4 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__libc_exit_fini.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__libc_exit_fini.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 4, (4,4) ∈ entryMap (Fn.__libc_exit_fini.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__libc_exit_fini` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "__libc_exit_fini" := by
  chat_register_symbol "__libc_exit_fini" Fn.__libc_exit_fini.fn place___libc_exit_fini Fn.__libc_exit_fini.instrs_from0 Fn.__libc_exit_fini.blocks_past Fn.__libc_exit_fini.instrs_b0
    Tables.LibcExitFini.checked, Locality.LibcExitFini.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.LibcExitFini
