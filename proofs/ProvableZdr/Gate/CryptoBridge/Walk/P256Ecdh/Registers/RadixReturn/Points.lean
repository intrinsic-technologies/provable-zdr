-- Generated from the linked ECDH RadixReturn instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Program
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixReturn
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk (Address Window ScalarRow offsetAdd offsetSub)
open scoped InverseWalk
open Sec1.Coordinate (Area Facts Point Changes)

def layout : Layout := ⟨136,32,0,65⟩
def pointers00 : Facts := [((.reg 4),(.relative .stack 152))]
def pointers01 : Facts := [((.reg 4),(.relative .stack 40))]
def pointers02 : Facts := []

def p10ba7f : Point := ⟨0x10ba7f,.none,pointers01⟩
def p10ba82 : Point := ⟨0x10ba82,.none,pointers01⟩
def p10ba86 : Point := ⟨0x10ba86,.none,pointers00⟩
def p10ba87 : Point := ⟨0x10ba87,.none,pointers02⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixReturn
