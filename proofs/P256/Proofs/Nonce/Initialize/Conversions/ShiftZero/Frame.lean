import P256.Proofs.Field.Representation
import P256.Proofs.Program.ScalarFrame.Memory
import P256.Proofs.Common.Encoding.Serialize.Convert.SavePointer
import X86Proofs.Program.Compose

set_option autoImplicit false

open P256.Proofs.Program (memoryRegion_contains_add memoryRegion_memReadable stack_region_end)

namespace P256.Proofs.Nonce.Initialize.Conversions.ShiftZero

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

open P256.Proofs.Program

theorem agrees_of_footprint {s t : RamState} {small large : List Component}
    (h : AgreesExcept small s t)
    (hreg : ∀ c ∈ small, c.isMem = false → c ∈ large)
    (hmem : ∀ c ∈ small, ∀ a, c.Covers a → ∃ d ∈ large, d.Covers a) :
    AgreesExcept large s t := by
  refine ⟨?_, ?_, h.rest, h.grow⟩
  · intro c hc hm
    exact h.agree c (fun hs => hc (hreg c hs hm)) hm
  · intro a ha
    apply h.memory a
    intro c hc hcover
    obtain ⟨d, hd, hcover'⟩ := hmem c hc a hcover
    exact ha d hd hcover'

variable [Bindings] {s t u : RamState} {boundary : ReturnBoundary}

end P256.Proofs.Nonce.Initialize.Conversions.ShiftZero
