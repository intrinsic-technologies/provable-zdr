import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotAnchors
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv

/-! # Child-slot anchors for callers with a global source-facts supplier -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Machine X86 X86Proofs CallSetup Census
  Census.Prov

/-- The invariant's source facts at every reachable state. The main proof proves it as
`Invariant.sourceFacts` (Machine/Invariant.lean), still modulo the main proof's open claims, so the
`_of` theorems below take it as an argument and stay at three axioms. -/
def SourceFactsOfInv : Prop := ∀ {h s w}, Invariant installed h s w → SourceFacts h s

/-- The engine's parts from the source facts (`Sub.Kept.parts_of_inv`'s construction). -/
theorem parts_of_src {h s} (src : SourceFacts h s) : Sub.Kept.Parts h s :=
  Sub.Kept.parts_of_src src

theorem bootSlotClear_of (facts : SourceFactsOfInv) {Src : List Edge → KernelState → Prop} :
    BootSlotClear Src :=
  fun inv _ _ sel pc => bootSlotClear_at inv (facts inv) sel pc

theorem forkArmed_of (facts : SourceFactsOfInv) {Src : List Edge → KernelState → Prop}
    (slot : ChildSlotStep Src) : ForkArmed Src :=
  fun inv _ past sel pc _ => forkArmed_at slot inv (facts inv) past sel pc

/-! ### With the main proof's source facts -/

end ProvableZdr.Gate.Proof.Sub.MTruncate
