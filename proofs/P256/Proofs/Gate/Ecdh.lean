import P256.Gate
import P256.Proofs.EcdhWrapper
import P256.Proofs.Sec1.Affine

namespace P256.Gate

theorem ecdh_succeeds_with_status_zero : EcdhSucceeds := by
  intro b s sk pk hb hm hc
  exact Proofs.EcdhWrapper.ecdh_success_of_raw
    (fun _ _ _ pre ↦ Proofs.Sec1.Affine.affine_decode_correct pre) hb hm hc

end P256.Gate
