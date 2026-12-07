import AesGcm.Spec.GCM

namespace AesGcm.Proofs

theorem size_vector_byteArray (v : Vector UInt8 n) : (⟨v.toArray⟩ : ByteArray).size = n :=
  v.size_toArray

open AesGcm.Spec

end AesGcm.Proofs
