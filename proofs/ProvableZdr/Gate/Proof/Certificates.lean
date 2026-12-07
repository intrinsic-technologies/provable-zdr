import ProvableZdr.Gate.CryptoBridge.AesGcm.Invocation
import ProvableZdr.Gate.CryptoBridge.AesGcm.CallerMemory
import ProvableZdr.Gate.CryptoBridge.Walk.P256Leaves
import ProvableZdr.Gate.Proof.Crypto.KeyInvocation
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Remaining

namespace ProvableZdr.Gate.Proof.Crypto
open CryptoBridge

theorem aesGcmCertificate : ImageCertificate .aesGcm := by
  constructor
  intro wrapper args h e ret state r v op image reached endpoint call entry _ observed ready valid footprint fuel f run
  obtain ⟨c,same,_⟩ := CryptoBridge.AesGcm.invocation wrapper args r v image reached endpoint call entry
    observed ready valid footprint run
  exact ⟨c,same⟩

/-- Physical cursor transitions for the four measured P-256 entries. -/
theorem p256KeyRows (w : Wrapper) (image : (operation w).2.image = .p256) :
    KeyRowsFor w P256Body.table :=
  P256Body.p256KeyRowsOfLeaves P256Body.Leaves.all w image

/-- Physical cursor transitions for the two measured HKDF entries. -/
theorem hkdfKeyRows (w : Wrapper) (image : (operation w).2.image = .hkdf) :
    KeyRowsFor w HkdfBody.table :=
  HkdfRows.ofHmacRows HkdfRows.remainingRows w image

theorem p256Certificate : ImageCertificate .p256 :=
  p256CertificateOfTable P256Body.table p256KeyRows

theorem hkdfCertificate : ImageCertificate .hkdf :=
  hkdfCertificateOfTable HkdfBody.table hkdfKeyRows

end ProvableZdr.Gate.Proof.Crypto
