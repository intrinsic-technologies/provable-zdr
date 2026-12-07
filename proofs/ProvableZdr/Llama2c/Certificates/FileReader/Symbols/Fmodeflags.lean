import ProvableZdr.Llama2c.Certificates.FileReader.Register
import ProvableZdr.Llama2c.Certificates.FileReader.Tables.Fmodeflags
import ProvableZdr.Llama2c.Certificates.FileReader.Locality.Fmodeflags

namespace ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Fmodeflags
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio.Interior ProvableZdr.Llama2c.Certificates.FileReader.Closure ProvableZdr.Llama2c.Certificates.FileReader.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__fmodeflags.ir place___fmodeflags).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__fmodeflags.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__fmodeflags.ir place___fmodeflags) b := by
  have inside : b < 10 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__fmodeflags.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body, found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__fmodeflags.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 10, (4,4) ∈ entryMap (Fn.__fmodeflags.live i.val) := by decide +kernel
  exact .inl (finite ⟨b, inside⟩)

/-- The linked `__fmodeflags` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : RegisteredFor fileDepth fileMaxDepth fileMember "__fmodeflags" := by
  file_register_symbol "__fmodeflags" Fn.__fmodeflags.fn place___fmodeflags Fn.__fmodeflags.instrs_from0,
    Fn.__fmodeflags.blocks_past Fn.__fmodeflags.instrs_b0
    Tables.Fmodeflags.checked, ProvableZdr.Llama2c.Certificates.FileReader.Locality.Fmodeflags.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.FileReader.Symbols.Fmodeflags
