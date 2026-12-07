import ProvableZdr.Llama2c.Certificates.ChatCode.Register
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.LctransImpl
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.LctransImpl

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.LctransImpl
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem entriesLive (b : Nat) (present : ((Fn.__lctrans_impl.ir place___lctrans_impl).blocks b).isSome = true) :
    (4,4) ∈ ((Fn.__lctrans_impl.funcInstrs code (fun _ h => h)).instrs b).map ∨ DeadBlock (Fn.__lctrans_impl.ir place___lctrans_impl) b := by
  have inside : b < 1 := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [Fn.__lctrans_impl.blocks_past _ b beyond] at present
    contradiction
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.__lctrans_impl.funcInstrs code (fun _ h => h)).block b body found).entry]
  have finite : ∀ i : Fin 1, (4,4) ∈ entryMap (Fn.__lctrans_impl.live i.val) := by decide +kernel
  exact .inl (finite ⟨b,inside⟩)

/-- The linked `__lctrans_impl` has the certified depths, entry maps, and timer-local bodies. -/
theorem registered : ChatRegistered "__lctrans_impl" := by
  chat_register_symbol "__lctrans_impl" Fn.__lctrans_impl.fn place___lctrans_impl Fn.__lctrans_impl.instrs_from0 Fn.__lctrans_impl.blocks_past Fn.__lctrans_impl.instrs_b0
    Tables.LctransImpl.checked, Locality.LctransImpl.blocks, entriesLive

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.LctransImpl
