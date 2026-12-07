-- Generated from the linked ECDH Select instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Program
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Select
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk (Address Window ScalarRow offsetAdd offsetSub)
open scoped InverseWalk
open Sec1.Coordinate (Area Facts Point Changes)

def layout : Layout := ⟨16,32,32,32⟩
def pointers00 : Facts := [((.reg 0),(.relative .output 0)),((.reg 2),(.relative .right 0)),((.reg 4),(.relative .stack 159))]
def pointers01 : Facts := [((.reg 0),(.relative .output 0)),((.reg 2),(.relative .right 0)),((.reg 6),(.relative .input 0)),((.reg 4),(.relative .stack 159))]
def pointers02 : Facts := [((.reg 0),(.relative .output 0)),((.reg 2),(.relative .right 0))]
def pointers03 : Facts := [((.reg 0),(.relative .output 0))]
def pointers04 : Facts := [((.reg 7),(.relative .output 0)),((.reg 2),(.relative .right 0)),((.reg 6),(.relative .input 0)),((.reg 4),(.relative .stack 159))]
def pointers05 : Facts := [((.reg 7),(.relative .output 0)),((.reg 2),(.relative .right 0)),((.reg 6),(.relative .input 0)),((.reg 4),(.relative .stack 160))]
def pointers06 : Facts := []

def p113260 : Point := ⟨0x113260,.none,pointers05⟩
def p113264 : Point := ⟨0x113264,.none,pointers04⟩
def p113267 : Point := ⟨0x113267,.none,pointers01⟩
def p11326a : Point := ⟨0x11326a,.none,pointers01⟩
def p11326e : Point := ⟨0x11326e,.none,pointers01⟩
def p113272 : Point := ⟨0x113272,.none,pointers01⟩
def p113276 : Point := ⟨0x113276,.none,pointers00⟩
def p113279 : Point := ⟨0x113279,.none,pointers00⟩
def p11327c : Point := ⟨0x11327c,.none,pointers00⟩
def p113280 : Point := ⟨0x113280,.none,pointers02⟩
def p113283 : Point := ⟨0x113283,.none,pointers02⟩
def p113287 : Point := ⟨0x113287,.none,pointers02⟩
def p113289 : Point := ⟨0x113289,.zero,pointers02⟩
def p11328d : Point := ⟨0x11328d,.none,pointers02⟩
def p11328f : Point := ⟨0x11328f,.zero,pointers02⟩
def p113293 : Point := ⟨0x113293,.none,pointers02⟩
def p113297 : Point := ⟨0x113297,.none,pointers02⟩
def p113299 : Point := ⟨0x113299,.zero,pointers02⟩
def p11329d : Point := ⟨0x11329d,.none,pointers02⟩
def p1132a1 : Point := ⟨0x1132a1,.none,pointers03⟩
def p1132a3 : Point := ⟨0x1132a3,.zero,pointers03⟩
def p1132a7 : Point := ⟨0x1132a7,.none,pointers03⟩
def p1132aa : Point := ⟨0x1132aa,.none,pointers03⟩
def p1132ae : Point := ⟨0x1132ae,.none,pointers03⟩
def p1132b2 : Point := ⟨0x1132b2,.none,pointers03⟩
def p1132b6 : Point := ⟨0x1132b6,.none,pointers06⟩
def p1132ba : Point := ⟨0x1132ba,.none,pointers06⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Select
