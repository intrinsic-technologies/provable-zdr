import ProvableZdr.Gate.CryptoBridge.Walk.P256Rows
import ProvableZdr.Gate.CryptoBridge.Walk.PublicReturn
import ProvableZdr.Gate.CryptoBridge.Walk.PublicPointRows
import ProvableZdr.Gate.CryptoBridge.Walk.FieldAddition
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineField
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineEquation

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof.Crypto

/-! The public point routine calls the same field routines as SEC1 and ECDH:
selection at 0x114380 and multiplication at 0x113890. Its premises are those
shared providers, restated. -/

theorem publicSelectOf (select : Sec1.FieldSelectRows) : PublicSelectRows :=
  fun flag x y => select flag x y

theorem publicMultiplyOf (multiply : Sec1.FieldMultiplyRows) : PublicMultiplyRows :=
  fun x y => multiply x y

/-- Instruction-row proofs used to assemble the four P-256 wrappers. -/
structure P256Leaves : Prop where
  /-- 0x114380, shared by SEC1, ECDH and the public point. -/
  select : Sec1.FieldSelectRows
  /-- 0x113890, shared by SEC1, ECDH and the public point. -/
  multiply : Sec1.FieldMultiplyRows
  /-- 0x114090, shared by ECDH (`EcdhInverseRows`) and the public point. -/
  inverse : PublicInverseRows
  /-- 0x103250, the projective multiplication loop. -/
  loop : ProjectiveLoopRows
  /-- 0x110d70, the SEC1 serializer called by the public-key wrapper. -/
  serializer : SerializerRows
  /-- The SEC1 wrapper through its first return. -/
  sec1 : KeyRowsFor .sec1 table
  /-- The ECDH wrapper through its first return. -/
  ecdh : KeyRowsFor .ecdh table

/-- The P-256 image rows for all four measured wrappers. -/
theorem p256KeyRowsOfLeaves (leaves : P256Leaves) (w : Wrapper) (image : (operation w).2.image = .p256) :
    KeyRowsFor w table :=
  rowsOfWrappers
    (publicKeyRowsOfNested
      (publicPointRowsOf leaves.loop leaves.inverse (publicSelectOf leaves.select)
        (publicMultiplyOf leaves.multiply))
      leaves.serializer)
    leaves.sec1 leaves.ecdh w image

end ProvableZdr.Gate.CryptoBridge.P256Body
