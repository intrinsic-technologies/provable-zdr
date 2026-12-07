import ProvableZdr.Gate.Proof.Crypto.Certified
import P256.Proofs
import Hkdf.Proofs.ExpandFromPrk.Contract
import Hkdf.Proofs.Extract

namespace ProvableZdr.Gate.Proof.Crypto

theorem secretKeyFromBytes : Contract secretOp :=
  ⟨secretRuns P256.Proofs.Calls.p256_secret_key_from_bytes_writes_secret_key_or_rejects_scalar,
   secretCorrect P256.Gate.secret_key_from_bytes_succeeds_with_status_zero
     P256.Proofs.Calls.p256_secret_key_from_bytes_writes_secret_key_or_rejects_scalar⟩

theorem publicKey : Contract publicOp :=
  ⟨publicRuns P256.Gate.public_key_succeeds_with_status_zero,
   publicCorrect P256.Gate.public_key_succeeds_with_status_zero⟩

theorem sec1Decode : Contract sec1Op :=
  ⟨sec1Runs P256.Proofs.Calls.p256_public_key_from_sec1_bytes_writes_public_key_or_rejects_encoding,
   sec1Correct P256.Gate.sec1_decode_succeeds_with_status_zero
     P256.Proofs.Calls.p256_public_key_from_sec1_bytes_writes_public_key_or_rejects_encoding⟩

theorem ecdh : Contract ecdhOp :=
  ⟨ecdhRuns P256.Gate.ecdh_succeeds_with_status_zero,
   ecdhCorrect P256.Gate.ecdh_succeeds_with_status_zero⟩

theorem labeledExtract : Contract extractOp :=
  ⟨extractRuns Hkdf.Statements.hkdf_sha256_extract_writes_prk_of_salt_and_ikm,
   extractCorrect Hkdf.Statements.hkdf_sha256_extract_writes_prk_of_salt_and_ikm⟩

theorem labeledExpand : Contract expandOp :=
  ⟨expandRuns Hkdf.Statements.hkdf_sha256_expand_writes_okm_or_rejects_lengths,
   expandCorrect Hkdf.Statements.hkdf_sha256_expand_writes_okm_or_rejects_lengths⟩

end ProvableZdr.Gate.Proof.Crypto
