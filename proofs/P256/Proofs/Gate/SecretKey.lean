import P256.Proofs.Gate.SecretKeyOfRelease
import P256.Proofs.Calls.SecretKey

namespace P256.Gate

theorem secret_key_from_bytes_succeeds_with_status_zero : SecretKeyFromBytesSucceeds :=
  secret_key_from_bytes_succeeds_with_status_zero_of_release
    P256.Proofs.Calls.p256_secret_key_from_bytes_writes_secret_key_or_rejects_scalar

end P256.Gate
