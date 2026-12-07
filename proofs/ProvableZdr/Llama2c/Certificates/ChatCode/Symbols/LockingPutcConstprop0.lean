import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.LockingPutcConstprop0
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.LockingPutcConstprop0

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.LockingPutcConstprop0
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.locking_putc_constprop_0.ir place_locking_putc_constprop_0).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.locking_putc_constprop_0.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.locking_putc_constprop_0.ir place_locking_putc_constprop_0) b := by
  have inside : b < 16 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.locking_putc_constprop_0.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.locking_putc_constprop_0.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 16, (4,4) ∈ entryMap (Fn.locking_putc_constprop_0.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `locking_putc.constprop.0` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "locking_putc.constprop.0" := by
  chat_register_symbol "locking_putc.constprop.0" Fn.locking_putc_constprop_0.fn place_locking_putc_constprop_0 Fn.locking_putc_constprop_0.instrs_from0 Fn.locking_putc_constprop_0.blocks_past Fn.locking_putc_constprop_0.instrs_b0
    Tables.LockingPutcConstprop0.checked, Locality.LockingPutcConstprop0.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.LockingPutcConstprop0
