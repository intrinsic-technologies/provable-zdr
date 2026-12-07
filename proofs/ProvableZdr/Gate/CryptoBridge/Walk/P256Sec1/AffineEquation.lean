import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineBinary
import P256.Proofs.Sec1.Affine.Uncompressed.Curve.FieldOperations

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto X86 X86.Machine X86.UserProcess X86Proofs
open Prelude P256.Proofs.Program
open P256.Proofs.Sec1.Affine.Uncompressed.Curve
attribute [local instance] bodyBindings

abbrev FieldMultiplyRows : Prop := BinaryFieldRows 0x113890 280 (fun _ => True) multiplyMod
abbrev FieldAdditionRows : Prop := BinaryFieldRows 0x1137c0 16 (fun _ => True) addMod

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
