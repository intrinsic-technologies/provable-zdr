import Crypto.TracedBlock

namespace Crypto.TracedBlock
open X86 X86.Machine X86.UserProcess X86Proofs

/-- The four obligations of effect weakening also retain the per-instruction
footprint. The last obligation preserves all memory components of the old effect. -/
theorem finishWith [Bindings] {decode b P code E E' n}
    (weaken : ∀ s t, P s → (E s : Effect).Holds s t →
      (E s).rip = (E' s : Effect).rip ∧ (∀ w ∈ (E' s).writes, w ∈ (E s).writes) ∧
      (∀ i, FlagWeaker ((E s).flag s i) ((E' s).flag s i)) ∧
      ∀ c ∈ (E s).components, c ∈ (E' s).components ∨ c.KeptBy (E s) s) :
    TracedBlock decode b P code E n → TracedBlock decode b P code E' n := by
  intro block s ready loaded pre
  obtain ⟨t, steps, rd, code, held, trace⟩ := block s ready loaded pre
  obtain ⟨rip, writes, flags, keep⟩ := weaken s t pre held
  exact ⟨t, steps, rd, code, held.weaken rip writes flags keep,
    trace.mono (fun _ hit => writesByte_weaken keep hit)⟩

end Crypto.TracedBlock
