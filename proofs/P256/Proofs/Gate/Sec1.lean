import P256.Proofs.Gate.Sec1OfRelease
import P256.Proofs.Calls.Sec1

namespace P256.Gate

theorem sec1_decode_succeeds_with_status_zero : Sec1DecodeSucceeds :=
  sec1_decode_succeeds_with_status_zero_of_release
    P256.Proofs.Calls.p256_public_key_from_sec1_bytes_writes_public_key_or_rejects_encoding

end P256.Gate
