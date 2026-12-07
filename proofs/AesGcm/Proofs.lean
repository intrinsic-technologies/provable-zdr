import AesGcm.Gate
import AesGcm.Proofs.Main
import Crypto.Compat.Ram

namespace AesGcm.Gate

theorem gcm_open : GcmOpen :=
  gcm_open_of_contract Statements.aes128gcm_decrypt_in_place_writes_plaintext_or_rejects

theorem gcm_seal : GcmSeal :=
  gcm_seal_of_contract
    Statements.aes128gcm_encrypt_in_place_writes_ciphertext_and_tag_or_fails_without_room

end AesGcm.Gate
