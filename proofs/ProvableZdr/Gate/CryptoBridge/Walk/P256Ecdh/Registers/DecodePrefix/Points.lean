-- Generated from the linked ECDH DecodePrefix instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Program
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.DecodePrefix
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk (Address Window ScalarRow offsetAdd offsetSub)
open scoped InverseWalk
open Sec1.Coordinate (Area Facts Point Changes)

def layout : Layout := ⟨72,32,0,33⟩
def pointers00 : Facts := [((.reg 4),(.relative .stack 104))]
def pointers01 : Facts := [((.reg 6),(.relative .input 0)),((.reg 4),(.relative .stack 104))]
def pointers02 : Facts := [((.reg 6),(.relative .input 0)),((.reg 4),(.relative .stack 120))]
def pointers03 : Facts := [((.reg 6),(.relative .input 0)),((.reg 4),(.relative .stack 128))]
def pointers04 : Facts := [((.reg 6),(.relative .input 0)),((.reg 4),(.relative .stack 136))]
def pointers05 : Facts := [((.reg 6),(.relative .input 0)),((.reg 4),(.relative .stack 144))]
def pointers06 : Facts := [((.reg 6),(.relative .input 0)),((.reg 4),(.relative .stack 152))]
def pointers07 : Facts := [((.reg 6),(.relative .input 0)),((.reg 4),(.relative .stack 160))]
def pointers08 : Facts := []

def p112ed0 : Point := ⟨0x112ed0,.none,pointers07⟩
def p112ed2 : Point := ⟨0x112ed2,.none,pointers06⟩
def p112ed4 : Point := ⟨0x112ed4,.none,pointers05⟩
def p112ed6 : Point := ⟨0x112ed6,.none,pointers04⟩
def p112ed8 : Point := ⟨0x112ed8,.none,pointers03⟩
def p112ed9 : Point := ⟨0x112ed9,.none,pointers02⟩
def p112edd : Point := ⟨0x112edd,.none,pointers01⟩
def p112ee0 : Point := ⟨0x112ee0,.none,pointers01⟩
def p112ee4 : Point := ⟨0x112ee4,.none,pointers01⟩
def p112ee7 : Point := ⟨0x112ee7,.none,pointers01⟩
def p112eea : Point := ⟨0x112eea,.none,pointers01⟩
def p112eee : Point := ⟨0x112eee,.none,pointers01⟩
def p112ef1 : Point := ⟨0x112ef1,.none,pointers01⟩
def p112ef4 : Point := ⟨0x112ef4,.none,pointers01⟩
def p112ef8 : Point := ⟨0x112ef8,.none,pointers00⟩
def p112efb : Point := ⟨0x112efb,.none,pointers00⟩
def p112f05 : Point := ⟨0x112f05,.none,pointers00⟩
def p112f08 : Point := ⟨0x112f08,.none,pointers00⟩
def p112f0b : Point := ⟨0x112f0b,.none,pointers00⟩
def p112f0e : Point := ⟨0x112f0e,.none,pointers00⟩
def p112f11 : Point := ⟨0x112f11,.none,pointers00⟩
def p112f15 : Point := ⟨0x112f15,.none,pointers00⟩
def p112f1a : Point := ⟨0x112f1a,.none,pointers00⟩
def p112f1f : Point := ⟨0x112f1f,.none,pointers00⟩
def p112f21 : Point := ⟨0x112f21,.none,pointers00⟩
def p112f26 : Point := ⟨0x112f26,.none,pointers00⟩
def p112f28 : Point := ⟨0x112f28,.none,pointers00⟩
def p112f2c : Point := ⟨0x112f2c,.none,pointers00⟩
def p112f36 : Point := ⟨0x112f36,.none,pointers00⟩
def p112f39 : Point := ⟨0x112f39,.none,pointers00⟩
def p112f3c : Point := ⟨0x112f3c,.none,pointers00⟩
def p112f3f : Point := ⟨0x112f3f,.none,pointers00⟩
def p112f42 : Point := ⟨0x112f42,.none,pointers00⟩
def p112f45 : Point := ⟨0x112f45,.none,pointers00⟩
def p112f49 : Point := ⟨0x112f49,.none,pointers00⟩
def p112f4e : Point := ⟨0x112f4e,.none,pointers00⟩
def p112f50 : Point := ⟨0x112f50,.none,pointers00⟩
def p112f55 : Point := ⟨0x112f55,.none,pointers00⟩
def p112f59 : Point := ⟨0x112f59,.none,pointers00⟩
def p112f5c : Point := ⟨0x112f5c,.none,pointers00⟩
def p112f5f : Point := ⟨0x112f5f,.none,pointers00⟩
def p112f62 : Point := ⟨0x112f62,.none,pointers00⟩
def p112f65 : Point := ⟨0x112f65,.none,pointers00⟩
def p112f68 : Point := ⟨0x112f68,.none,pointers00⟩
def p112f6c : Point := ⟨0x112f6c,.none,pointers00⟩
def p112f71 : Point := ⟨0x112f71,.none,pointers00⟩
def p112f76 : Point := ⟨0x112f76,.none,pointers00⟩
def p112f7a : Point := ⟨0x112f7a,.none,pointers00⟩
def p112f7d : Point := ⟨0x112f7d,.none,pointers00⟩
def p112f80 : Point := ⟨0x112f80,.none,pointers00⟩
def p112f8a : Point := ⟨0x112f8a,.none,pointers00⟩
def p112f8d : Point := ⟨0x112f8d,.none,pointers00⟩
def p112f90 : Point := ⟨0x112f90,.none,pointers00⟩
def p112f93 : Point := ⟨0x112f93,.none,pointers00⟩
def p112f97 : Point := ⟨0x112f97,.none,pointers00⟩
def p112f9c : Point := ⟨0x112f9c,.none,pointers00⟩
def p112fa1 : Point := ⟨0x112fa1,.none,pointers08⟩
def p112fa3 : Point := ⟨0x112fa3,.none,pointers08⟩
def p112fa6 : Point := ⟨0x112fa6,.none,pointers08⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.DecodePrefix
