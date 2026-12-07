-- Generated from the linked ECDH Convert instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Convert.Edges.Page000
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Convert.Edges.Page001
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Convert.Edges.Page002
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Convert.Edges.Page003

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Convert
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk (Address Window ScalarRow offsetAdd offsetSub)
open scoped InverseWalk
open Sec1.Coordinate (Area Facts Point Changes)

theorem bodyBlock : Block layout 93 p107d00 p107e30 :=
  block000.append (block001.append (block002.append (block003)))

end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Convert
