-- Generated from the linked ECDH RadixReturn instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.RadixReturn.Edges.Page000

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixReturn
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk (Address Window ScalarRow offsetAdd offsetSub)
open scoped InverseWalk
open Sec1.Coordinate (Area Facts Point Changes)

theorem bodyBlock : Block layout 3 p10ba7f p10ba87 :=
  block000

end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixReturn
