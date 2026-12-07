import Crypto.TracedBlock

set_option autoImplicit false
namespace Crypto.TracedBlock
open X86 X86.Machine X86.UserProcess X86Proofs

/-- Dropping the decoded-store record keeps the endpoint effect and the exact count. -/
theorem forget [Bindings] {decode : RamState → Option (List Write)} {b : ReturnBoundary} {P : RamState → Prop}
    {code : CodeMap} {E : RamState → Effect} {n : Nat} (block : TracedBlock decode b P code E n) :
    TracedBlock (fun _ => some []) b P code E n := by
  intro s ready loaded pre
  obtain ⟨t,run,ready',loaded',effect,trace⟩ := block s ready loaded pre
  refine ⟨t,run,ready',loaded',effect,?_⟩
  intro j hj
  apply (trace j hj).map
  exact fun _ _ => ⟨[],rfl,by rintro _ ⟨_,h,_⟩; cases h⟩

end Crypto.TracedBlock
