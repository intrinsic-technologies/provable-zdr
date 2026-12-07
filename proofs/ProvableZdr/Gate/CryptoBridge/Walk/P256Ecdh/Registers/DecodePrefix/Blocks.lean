-- Generated from the linked ECDH DecodePrefix instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.DecodePrefix.Edges.Page000
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.DecodePrefix.Edges.Page001
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.DecodePrefix.Edges.Page002

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.DecodePrefix
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk (Address Window ScalarRow offsetAdd offsetSub)
open scoped InverseWalk
open Sec1.Coordinate (Area Facts Point Changes)

theorem bodyBlock : Block layout 58 p112ed0 p112fa6 :=
  block000.append (block001.append (block002))

end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.DecodePrefix
