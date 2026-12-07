import ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Vfscanf
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Vfscanf

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Vfscanf
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private theorem entriesLive (b : Nat) (present : ((Fn.vfscanf.ir place_vfscanf).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.vfscanf.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlockExt (Fn.vfscanf.ir place_vfscanf) b := by
  have inside : b < 288 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.vfscanf.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.vfscanf.funcInstrs code (fun _ h => h)).block b body found).entry]
  exact live_or_dead_of_list (n := 288) (blocks := [73, 261, 266])
    (by kernel_rfl) (by decide +kernel) inside

/-- The linked `vfscanf` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegisteredExt "vfscanf" := by
  chat_register_symbol_ext "vfscanf" Fn.vfscanf.fn place_vfscanf Fn.vfscanf.instrs_from0 Fn.vfscanf.blocks_past Fn.vfscanf.instrs_b0
    Tables.Vfscanf.checked, Locality.Vfscanf.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Vfscanf
