-- Generated from the linked ECDH DecodeSuffix instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.DecodeSuffix.Edges.Page000

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.DecodeSuffix
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk (Address Window ScalarRow offsetAdd offsetSub)
open scoped InverseWalk
open Sec1.Coordinate (Area Facts Point Changes)

theorem bodyBlock : Block layout 12 p112fab p112fcd :=
  block000

end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.DecodeSuffix
