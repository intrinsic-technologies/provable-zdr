import P256.Gate
import P256.Proofs.SecretKeyFromBytes.Model

namespace P256.Gate

theorem secret_key_from_bytes_succeeds_with_status_zero_of_release
    (release : Statements.p256_secret_key_from_bytes_writes_secret_key_or_rejects_scalar) : SecretKeyFromBytesSucceeds := by
  intro b s bytes result hb hm hc accepted
  obtain ⟨fuel, final, run, machine, bindings, saved, df, post⟩ :=
    release hb hm hc
  rw [accepted] at post
  obtain ⟨status, frame, output⟩ := post
  have size := Proofs.SecretKeyFromBytes.secretFromBytes_result_size accepted
  exact ⟨fuel, final, run, machine, bindings, saved, df, status,
    by simpa only [size] using readLength_of_readOutput output, frame, output⟩

end P256.Gate
