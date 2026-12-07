import ProvableZdr.Gate.Proof.Crypto.BodyDeployment

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate

/-- Checked rows, sequences and other table facts specialize to each outer
P-256 wrapper without repeating the binary decode. -/
theorem forWrapper {w : Wrapper} (image : (operation w).2.image = .p256) {key}
    (P : {text : Text} → BodyTable text → Prop) (checked : P table) : P (keyBodyTable w key) := by
  cases w <;> first | exact checked | contradiction

end ProvableZdr.Gate.CryptoBridge.P256Body
