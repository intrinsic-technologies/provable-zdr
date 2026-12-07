import P256.Proofs.Sec1.Affine.Model

set_option autoImplicit false

namespace P256.Proofs.Sec1.Affine.Compact

open P256.Spec Standards.SECG.ECC

theorem decodePoint_eq_decompact {bytes : ByteArray}
    (size : bytes.size = 33) (tag : bytes.data[0]? = some 5) :
    P256.Spec.Points.decodePoint bytes = Points.decompact (Points.element bytes 1) := by
  unfold P256.Spec.Points.decodePoint
  split
  · rfl
  · rename_i rejected
    exact (rejected ⟨size, tag⟩).elim

end P256.Proofs.Sec1.Affine.Compact
