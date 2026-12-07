import ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.QsortR
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.QsortR

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.QsortR
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private theorem entriesLive (b : Nat) (present : ((Fn.__qsort_r.ir place___qsort_r).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__qsort_r.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlockExt (Fn.__qsort_r.ir place___qsort_r) b := by
  have inside : b < 41 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__qsort_r.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__qsort_r.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 41, (4,4) ∈ entryMap (Fn.__qsort_r.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__qsort_r` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegisteredExt "__qsort_r" := by
  chat_register_symbol_ext "__qsort_r" Fn.__qsort_r.fn place___qsort_r Fn.__qsort_r.instrs_from0 Fn.__qsort_r.blocks_past Fn.__qsort_r.instrs_b0
    Tables.QsortR.checked, Locality.QsortR.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.QsortR
