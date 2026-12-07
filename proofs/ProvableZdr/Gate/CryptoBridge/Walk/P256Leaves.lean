import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Rows
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.Radix
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.ScalarDecode
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.ScalarSelect
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.ScalarZero
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.FromMontgomery
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Coordinate.Verified
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.FieldEquality
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Rows
import ProvableZdr.Gate.CryptoBridge.Walk.P256KeyRows
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.FieldSelect
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.FieldMultiply
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Serializer
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Verified
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Double.Rows
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Rows

/-! P-256 leaf proofs at the CALL targets and wrappers used by the certificate. -/

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Leaves
open Proof.Crypto

/-- Field selection, 0x114380. -/
theorem fieldSelect : Sec1.FieldSelectRows := Sec1.fieldSelectRows
/-- Montgomery multiplication, 0x113890. -/
theorem fieldMultiply : Sec1.FieldMultiplyRows := Sec1.fieldMultiplyRows
/-- Field inversion, 0x114090. -/
theorem fieldInverse : PublicInverseRows := InverseWalk.fieldInverseOfCore InverseWalk.safeGcdCoreRows
/-- Projective multiplication loop, 0x103250. -/
theorem projectiveLoop : ProjectiveLoopRows :=
  LoopWalk.projectiveLoopRowsOf (LoopWalk.pointDoubleRows fieldMultiply) fieldMultiply
/-- SEC1 serializer, 0x110d70 (`serializerRows`). -/
theorem serializer : SerializerRows := serializerRows
/-- SEC1 wrapper (`sec1KeyRows` from the field leaves). -/
theorem sec1Wrapper : KeyRowsFor .sec1 table :=
  sec1KeyRows projectiveLoop Sec1.coordinateMontgomeryRows fieldSelect fieldMultiply fieldAdditionRows Sec1.fieldEqualityRows
/-- ECDH wrapper (`ecdhKeyRows`). -/
theorem ecdhWrapper : KeyRowsFor .ecdh table :=
  ecdhKeyRows ecdhScalarDecodeRows ecdhScalarSelectRows ecdhScalarZeroRows
    (uncompressedAffineRows Sec1.coordinateMontgomeryRows fieldSelect fieldMultiply fieldAdditionRows Sec1.fieldEqualityRows)
    fieldSelect (ecdhPointAddRowsOf fieldMultiply) ecdhRadixRows projectiveLoop fieldInverse fieldMultiply ecdhFromMontgomeryRows

theorem all : P256Leaves :=
  ⟨fieldSelect, fieldMultiply, fieldInverse, projectiveLoop, serializer, sec1Wrapper, ecdhWrapper⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Leaves
