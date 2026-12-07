import ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Decfloat
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Decfloat

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Decfloat
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private theorem entriesLive (b : Nat) (present : ((Fn.decfloat.ir place_decfloat).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.decfloat.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlockExt (Fn.decfloat.ir place_decfloat) b := by
  have inside : b < 211 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.decfloat.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.decfloat.funcInstrs code (fun _ h => h)).block b body found).entry]
  exact live_or_dead_of_list (n := 211) (blocks := [73, 77, 79, 92, 131, 132, 134, 137, 138, 139, 140, 142, 145, 146, 147, 149, 180, 182, 183, 185, 186, 187, 189, 190, 191, 193, 194, 195, 197, 198, 199, 200, 201, 202, 203, 204, 207])
    (by kernel_rfl) (by decide +kernel) inside

/-- The linked `decfloat` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegisteredExt "decfloat" := by
  chat_register_symbol_ext "decfloat" Fn.decfloat.fn place_decfloat Fn.decfloat.instrs_from0 Fn.decfloat.blocks_past Fn.decfloat.instrs_b0
    Tables.Decfloat.checked, Locality.Decfloat.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Decfloat
