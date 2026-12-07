import P256.Gate
import P256.Proofs.PublicKeyWrapper

namespace P256.Gate

theorem public_key_succeeds_with_status_zero : PublicKeySucceeds := by
  intro b s sk hb hm hc
  obtain ⟨fuel, final, run, machine, bindings, saved, df, status, size, frame, output⟩ :=
    Proofs.PublicKeyWrapper.public_key_correct hb hm hc
  exact ⟨fuel, final, run, machine, bindings, saved, df, status,
    by simpa only [size] using readLength_of_readOutput output, frame, output⟩

end P256.Gate
