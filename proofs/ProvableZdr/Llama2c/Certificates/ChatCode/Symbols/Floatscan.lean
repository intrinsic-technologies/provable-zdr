import ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Floatscan
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Floatscan

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Floatscan
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private theorem entriesLive (b : Nat) (present : ((Fn.__floatscan.ir place___floatscan).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__floatscan.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlockExt (Fn.__floatscan.ir place___floatscan) b := by
  have inside : b < 237 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__floatscan.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__floatscan.funcInstrs code (fun _ h => h)).block b body found).entry]
  exact live_or_dead_of_list (n := 237) (blocks := [64, 65, 66, 73, 74, 77, 78, 79, 93, 105, 119, 122, 123, 125, 129, 138, 148, 149, 151, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 164, 165, 166, 167, 168, 169, 170, 171, 172, 174, 175, 178, 188, 189, 190, 191, 192, 193, 194, 195, 229, 236])
    (by kernel_rfl) (by decide +kernel) inside

/-- The linked `__floatscan` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegisteredExt "__floatscan" := by
  chat_register_symbol_ext "__floatscan" Fn.__floatscan.fn place___floatscan Fn.__floatscan.instrs_from0 Fn.__floatscan.blocks_past Fn.__floatscan.instrs_b0
    Tables.Floatscan.checked, Locality.Floatscan.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Floatscan
