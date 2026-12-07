import Hkdf.Proofs.NewExpand.Expand.Entry
import Hkdf.Proofs.NewExpand.Expand.Return
import Hkdf.Proofs.Common.Model

namespace Hkdf.Proofs.NewExpand.Expand

open Hkdf.Spec.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs

/-- A zero or oversized output takes the return path before the body reads
either the HMAC state or any of the info descriptors. -/
theorem early [Bindings] {entry : RamState} {boundary : ReturnBoundary} {length : Nat}
    (pre : ExpandEntryPre entry boundary length) (key info : ByteArray) (enough : 32 ≤ key.size)
    (lengthCase : length = 0 ∨ 8160 < length) :
    ∃ final, ExpandResult entry final boundary key info length := by
  obtain ⟨s, state⟩ := dispatch pre
  apply finish pre state.toSavedFrame (state.pc.trans (ite_eq_left lengthCase))
  intro fits
  have zero : length = 0 := by omega
  subst length
  exact ⟨ByteArray.empty, Common.expandFromPrk_sha256_zero _ _ enough, rfl, fun i => Fin.elim0 i⟩

end Hkdf.Proofs.NewExpand.Expand
