-- Generated from the linked ECDH Select instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Select.Edges.Page000
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Select.Edges.Page001

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Select
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk (Address Window ScalarRow offsetAdd offsetSub)
open scoped InverseWalk
open Sec1.Coordinate (Area Facts Point Changes)

theorem bodyBlock : Block layout 26 p113260 p1132ba :=
  block000.append (block001)

end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Select
