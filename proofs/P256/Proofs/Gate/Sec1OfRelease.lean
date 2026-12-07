import P256.Gate
import P256.Proofs.Sec1.Model

namespace P256.Gate

theorem sec1_decode_succeeds_with_status_zero_of_release
    (release : Statements.p256_public_key_from_sec1_bytes_writes_public_key_or_rejects_encoding) : Sec1DecodeSucceeds := by
  intro b s encoded result hb hm hc decoded
  obtain ⟨fuel, final, run, machine, bindings, saved, df, post⟩ :=
    release hb hm hc
  rw [decoded] at post
  obtain ⟨status, frame, output⟩ := post
  have size := Proofs.Sec1.publicKeyFromSec1_result_size decoded
  exact ⟨fuel, final, run, machine, bindings, saved, df, status,
    by simpa only [size] using readLength_of_readOutput output, frame, output⟩

end P256.Gate
