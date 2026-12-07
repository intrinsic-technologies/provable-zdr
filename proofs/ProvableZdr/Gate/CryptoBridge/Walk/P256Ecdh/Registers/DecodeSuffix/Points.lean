-- Generated from the linked ECDH DecodeSuffix instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Program
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.DecodeSuffix
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk (Address Window ScalarRow offsetAdd offsetSub)
open scoped InverseWalk
open Sec1.Coordinate (Area Facts Point Changes)

def layout : Layout := ⟨72,32,0,33⟩
def pointers00 : Facts := [((.reg 3),(.relative .output 0)),((.reg 4),(.relative .stack 104))]
def pointers01 : Facts := [((.reg 4),(.relative .stack 104))]
def pointers02 : Facts := [((.reg 4),(.relative .stack 120))]
def pointers03 : Facts := [((.reg 4),(.relative .stack 128))]
def pointers04 : Facts := [((.reg 4),(.relative .stack 136))]
def pointers05 : Facts := [((.reg 4),(.relative .stack 144))]
def pointers06 : Facts := [((.reg 4),(.relative .stack 152))]
def pointers07 : Facts := []

def p112fab : Point := ⟨0x112fab,.none,pointers00⟩
def p112fae : Point := ⟨0x112fae,.none,pointers00⟩
def p112fb2 : Point := ⟨0x112fb2,.none,pointers00⟩
def p112fb6 : Point := ⟨0x112fb6,.none,pointers00⟩
def p112fba : Point := ⟨0x112fba,.none,pointers00⟩
def p112fbd : Point := ⟨0x112fbd,.none,pointers01⟩
def p112fc0 : Point := ⟨0x112fc0,.none,pointers01⟩
def p112fc4 : Point := ⟨0x112fc4,.none,pointers02⟩
def p112fc5 : Point := ⟨0x112fc5,.none,pointers03⟩
def p112fc7 : Point := ⟨0x112fc7,.none,pointers04⟩
def p112fc9 : Point := ⟨0x112fc9,.none,pointers05⟩
def p112fcb : Point := ⟨0x112fcb,.none,pointers06⟩
def p112fcd : Point := ⟨0x112fcd,.none,pointers07⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.DecodeSuffix
