import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Finalize
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandInnerHash
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandOuterHash

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge
open Hkdf.Proofs Hkdf.Proofs.Program Hkdf.Spec.Program Common Common.Machine NewExpand NewExpand.Expand Spec Spec.Gate
attribute [local instance] bodyBindings

/-- Finalize both SHA contexts and expose the physical prefix at the digest copy. -/
theorem finalize {e : Edge} {h ret state initial args entry s tick} {key message : ByteArray} {length : Nat}
    (v : EntryView e.after initial) (facts : CallFacts .expand args v h ret state)
    (atS : Covered v tick s) (caller : stackPtr entry = stackPtr initial-384)
    (pre : BodyPre entry (returnBoundary initial) key length)
    (saved : SavedFrame entry s (returnBoundary initial) length) (pos : 0 < length) (bound : length ≤ 8160)
    (pc : s.RIP = 0x2000f95a) (hmac : HmacAt s (stackPtr s+80) key message) :
    ∃ t, Finalize.Result entry s t (returnBoundary initial) length key message ∧ ∃ j, Covered v j t := by
  apply Finalize.runWith (fun t => ∃ j, Covered v j t) pre saved pos bound pc hmac
  · intro regions running stk avoid
    exact innerPrefix v facts atS caller pre running stk avoid saved.sp pc hmac.inner
  · rintro a hash sv ip bytes rem blocks words ⟨j,atA⟩
    exact innerHash v facts atA caller pre pos bound sv ip bytes rem blocks words
  · rintro b innerHash outerHash sv ip src dst inner outer blocks ⟨j,atB⟩
    exact finishOuter v facts atB caller pre pos bound sv ip src dst inner outer blocks

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
