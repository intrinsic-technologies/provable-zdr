import ProvableZdr.Llama2c.Main.Cleanup.RowSuffixCore
import ProvableZdr.Llama2c.Main.Cleanup.ReturnExpiry

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs

/-- The destructor-return endpoint of a row suffix. The suffix itself lives in
    `RowSuffixCore`, so modules that only need the structure avoid `ReturnExpiry`. -/
theorem RowSuffix.finish {l site outer now x}
    (edge : site=Site.freeSampler ∨ site=Site.freeTransformer) (back : RowStop l site outer x.machine)
    (ag : Agrees Img.instrs.lifting x) (boundary : SiteBoundary l site.back now) :
    RowSuffix l site outer (armedCount l.initial.external) now x :=
  finishWith (fun h => destructorReturnContinuation edge h)
    (fun h a e => externalAtDestructorReturn edge h a (Nat.le_refl _) e) back ag boundary

end ProvableZdr.Llama2c.Main.Cleanup
