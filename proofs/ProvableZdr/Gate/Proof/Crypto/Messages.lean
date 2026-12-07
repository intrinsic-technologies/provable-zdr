import ProvableZdr.Gate.Proof.Crypto.Certified
import AesGcm.Proofs

namespace ProvableZdr.Gate.Proof.Crypto

theorem gcmOpen : Contract openOp :=
  ⟨openRuns AesGcm.Gate.gcm_open, openCorrect AesGcm.Gate.gcm_open⟩

theorem gcmSeal : Contract sealOp :=
  ⟨sealRuns AesGcm.Gate.gcm_seal, sealCorrect AesGcm.Gate.gcm_seal⟩

end ProvableZdr.Gate.Proof.Crypto
