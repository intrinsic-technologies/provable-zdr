import ProvableZdr.Gate.Proof.Crypto.P256Model
import ProvableZdr.Spec.Gate.Statements
import P256.Proofs.PublicPoint.Encoding
import LinuxUserProofs.Process.EngineProjection

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Standards.SECG.ECC

theorem attestation_challenge_size {rx n} (got : challenge rx = some n) : n.size = 32 := by
  obtain ⟨⟨f, _⟩, _, result⟩ := Option.bind_eq_some_iff.mp got
  by_cases size : f.body.size = 32
  · simp [size, guard, bind, pure, Option.bind] at result
    exact result ▸ size
  · simp [size, guard, bind, Option.bind, failure, Alternative.failure] at result

/-- An accepted scalar is positive and strictly below the generator order,
so its public point has the full 65-byte uncompressed SEC1 encoding. -/
theorem attestation_public_key_size {seed key} (encoded : Hpke.publicKey seed = some key) : key.size = 65 := by
  rw [← Crypto.publicModel encoded]
  cases got : Keys.decodeSecret Hpke.domain seed with
  | none => simp [Hpke.publicKey,Keys.publicKey,got] at encoded
  | some d =>
    simp only [Keys.decodeSecret] at got
    split at got <;> try contradiction
    rename_i accepted
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at accepted
    exact P256.Proofs.PublicPoint.publicKeyOfSecret_size seed accepted.1.2 accepted.2

end ProvableZdr.Gate.Contracts.Wire
