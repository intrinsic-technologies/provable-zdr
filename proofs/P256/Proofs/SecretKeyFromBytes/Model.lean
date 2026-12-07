import P256.Spec.Program.Functions
import P256.Proofs.SecretKeyFromBytes.Encoding

set_option autoImplicit false

namespace P256.Proofs.SecretKeyFromBytes

open P256.Spec Standards.SECG.ECC

theorem secretOfBytes_eq (bytes : ByteArray) :
    Keys.secretOfBytes bytes =
      if bytes.size = 32 ∧ 0 < Arith.uint bytes ∧ Arith.uint bytes < Operations.domain.n
      then some (Arith.uint bytes) else none := by
  have width : (Operations.domain.n.log2 + 8) / 8 = 32 := by decide +kernel
  simp only [Keys.secretOfBytes, Standards.SECG.ECC.Keys.decodeSecret, width, Arith.uint,
    Arith.decodeBigEndian, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  congr 1
  exact propext and_assoc

theorem secretFromBytes_eq (bytes : ByteArray) :
    Keys.secretFromBytes #[bytes] =
      if bytes.size = 32 ∧ 0 < Arith.uint bytes ∧ Arith.uint bytes < Operations.domain.n
      then some (Keys.octets32 (Arith.uint bytes)) else none := by
  change (Keys.secretOfBytes bytes).map Keys.octets32 = _
  rw [secretOfBytes_eq]
  split <;> rfl

theorem octets32_size (value : Nat) : (Keys.octets32 value).size = 32 := by
  simp [Keys.octets32, Encoding.natToOctets, ByteArray.size]

theorem secretFromBytes_result_size {bytes result : ByteArray}
    (h : Keys.secretFromBytes #[bytes] = some result) : result.size = 32 := by
  rw [secretFromBytes_eq] at h
  split at h
  · cases h
    exact octets32_size _
  · contradiction

theorem secretKeyFromBytes_arguments (bytes : ByteArray) :
    Program.Routines.secretKeyFromBytes.arguments #[bytes] = true ↔ bytes.size = 32 := by
  simp [Program.Routines.secretKeyFromBytes, Functions.secretKeyFromBytesArguments,
    Arith.slices, Arith.hasSize]

theorem secretKeyFromBytes_outputBytes {bytes result : ByteArray}
    (h : Keys.secretFromBytes #[bytes] = some result) :
    Program.Routines.secretKeyFromBytes.outputBytes #[bytes] = 32 := by
  change Program.Routines.resultBytes (Keys.secretFromBytes #[bytes]) = 32
  rw [h]
  exact secretFromBytes_result_size h

theorem secretFromBytes_eq_input (bytes : ByteArray) :
    Keys.secretFromBytes #[bytes] =
      if bytes.size = 32 ∧ 0 < Arith.uint bytes ∧ Arith.uint bytes < Operations.domain.n
      then some bytes else none := by
  rw [secretFromBytes_eq]
  split
  · rename_i h
    congr 1
    change Standards.SECG.ECC.Encoding.natToOctets 32
      (Standards.SECG.ECC.Encoding.octetsToNat bytes) = bytes
    rw [← h.1]
    exact Encoding.natToOctets_octetsToNat bytes
  · rfl

end P256.Proofs.SecretKeyFromBytes
