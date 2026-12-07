import P256.Statements
import P256.Proofs.SecretKeyWrapper

namespace P256.Proofs.Calls

theorem p256_secret_key_from_bytes_writes_secret_key_or_rejects_scalar :
    Statements.p256_secret_key_from_bytes_writes_secret_key_or_rejects_scalar := by
  intro b s bytes hBindings hMachine hCall
  exact P256.Proofs.SecretKeyWrapper.correct hBindings hMachine hCall

end P256.Proofs.Calls
