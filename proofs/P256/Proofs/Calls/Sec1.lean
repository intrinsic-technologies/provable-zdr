import P256.Statements
import P256.Proofs.Sec1

namespace P256.Proofs.Calls

theorem p256_public_key_from_sec1_bytes_writes_public_key_or_rejects_encoding :
    Statements.p256_public_key_from_sec1_bytes_writes_public_key_or_rejects_encoding := by
  intro b s bytes hBindings hMachine hCall
  exact P256.Proofs.Sec1.Wrapper.correct_of_decoder
    (fun _ _ _ pre ↦ P256.Proofs.Sec1.Decode.decode_correct pre)
    hBindings hMachine hCall

end P256.Proofs.Calls
