import ProvableZdr.Gate.Proof.Crypto.Operation

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate Crypto Standards.SECG.ECC

/-- A successful return from the scalar validator leaves the exact accepted
candidate in its 32-byte result. Its validity suffices for the later public-key call. -/
theorem scalar_result {s t seed} (result : secretOp.result s t seed) (ok : success t) :
    (Hpke.publicKey seed).isSome ∧ wordAt t (reg s .rcx) seed.size ∧
      bytesAt t (reg s .rcx+8) seed := by
  change p256Result s t ((Keys.decodeSecret Hpke.domain seed).map (fun _ => seed)) at result
  cases accepted : Keys.decodeSecret Hpke.domain seed with
  | none =>
    rw [accepted] at result
    exact False.elim (result ok)
  | some d =>
    rw [accepted] at result
    refine ⟨?_, result.2⟩
    simp [Hpke.publicKey, Keys.publicKey, accepted]

end ProvableZdr.Gate.Proof.CallSetup
