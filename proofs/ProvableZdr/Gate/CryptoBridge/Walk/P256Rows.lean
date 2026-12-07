import ProvableZdr.Gate.CryptoBridge.Walk.SecretRows

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof.Crypto

/-- Dispatch an image-wide row request to its measured wrapper. -/
theorem rowsOfWrappers (publicRows : KeyRowsFor .publicKey table)
    (sec1Rows : KeyRowsFor .sec1 table) (ecdhRows : KeyRowsFor .ecdh table)
    (w : Wrapper) (image : (operation w).2.image = .p256) : KeyRowsFor w table := by
  cases w with
  | secretKey => exact secretKeyRows
  | publicKey => exact publicRows
  | sec1 => exact sec1Rows
  | ecdh => exact ecdhRows
  | extract | expand | openGcm | sealGcm => cases image

end ProvableZdr.Gate.CryptoBridge.P256Body
