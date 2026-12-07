-- Generated from the linked ECDH Convert instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Program
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Convert
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk (Address Window ScalarRow offsetAdd offsetSub)
open scoped InverseWalk
open Sec1.Coordinate (Area Facts Point Changes)

def layout : Layout := ⟨40,32,0,32⟩
def pointers00 : Facts := [((.reg 4),(.relative .stack 120))]
def pointers01 : Facts := [((.reg 4),(.relative .stack 128))]
def pointers02 : Facts := [((.reg 4),(.relative .stack 136))]
def pointers03 : Facts := [((.reg 4),(.relative .stack 144))]
def pointers04 : Facts := [((.reg 4),(.relative .stack 152))]
def pointers05 : Facts := [((.reg 7),(.relative .output 0)),((.reg 4),(.relative .stack 120))]
def pointers06 : Facts := [((.reg 7),(.relative .output 0)),((.reg 6),(.relative .input 0)),((.reg 4),(.relative .stack 120))]
def pointers07 : Facts := [((.reg 7),(.relative .output 0)),((.reg 6),(.relative .input 0)),((.reg 4),(.relative .stack 128))]
def pointers08 : Facts := [((.reg 7),(.relative .output 0)),((.reg 6),(.relative .input 0)),((.reg 4),(.relative .stack 136))]
def pointers09 : Facts := [((.reg 7),(.relative .output 0)),((.reg 6),(.relative .input 0)),((.reg 4),(.relative .stack 144))]
def pointers10 : Facts := [((.reg 7),(.relative .output 0)),((.reg 6),(.relative .input 0)),((.reg 4),(.relative .stack 152))]
def pointers11 : Facts := [((.reg 7),(.relative .output 0)),((.reg 6),(.relative .input 0)),((.reg 4),(.relative .stack 160))]
def pointers12 : Facts := []

def p107d00 : Point := ⟨0x107d00,.none,pointers11⟩
def p107d02 : Point := ⟨0x107d02,.none,pointers10⟩
def p107d04 : Point := ⟨0x107d04,.none,pointers09⟩
def p107d06 : Point := ⟨0x107d06,.none,pointers08⟩
def p107d08 : Point := ⟨0x107d08,.none,pointers07⟩
def p107d09 : Point := ⟨0x107d09,.none,pointers06⟩
def p107d0c : Point := ⟨0x107d0c,.none,pointers06⟩
def p107d0f : Point := ⟨0x107d0f,.none,pointers06⟩
def p107d12 : Point := ⟨0x107d12,.none,pointers06⟩
def p107d16 : Point := ⟨0x107d16,.none,pointers06⟩
def p107d20 : Point := ⟨0x107d20,.none,pointers06⟩
def p107d23 : Point := ⟨0x107d23,.none,pointers06⟩
def p107d26 : Point := ⟨0x107d26,.none,pointers06⟩
def p107d29 : Point := ⟨0x107d29,.none,pointers06⟩
def p107d2d : Point := ⟨0x107d2d,.none,pointers06⟩
def p107d30 : Point := ⟨0x107d30,.none,pointers06⟩
def p107d34 : Point := ⟨0x107d34,.carry,pointers06⟩
def p107d38 : Point := ⟨0x107d38,.none,pointers06⟩
def p107d3f : Point := ⟨0x107d3f,.none,pointers06⟩
def p107d42 : Point := ⟨0x107d42,.none,pointers06⟩
def p107d45 : Point := ⟨0x107d45,.none,pointers06⟩
def p107d48 : Point := ⟨0x107d48,.carry,pointers06⟩
def p107d4b : Point := ⟨0x107d4b,.none,pointers06⟩
def p107d51 : Point := ⟨0x107d51,.none,pointers06⟩
def p107d54 : Point := ⟨0x107d54,.none,pointers06⟩
def p107d57 : Point := ⟨0x107d57,.none,pointers06⟩
def p107d5a : Point := ⟨0x107d5a,.none,pointers06⟩
def p107d5d : Point := ⟨0x107d5d,.none,pointers06⟩
def p107d60 : Point := ⟨0x107d60,.carry,pointers06⟩
def p107d64 : Point := ⟨0x107d64,.none,pointers06⟩
def p107d67 : Point := ⟨0x107d67,.none,pointers06⟩
def p107d6a : Point := ⟨0x107d6a,.none,pointers06⟩
def p107d6d : Point := ⟨0x107d6d,.none,pointers06⟩
def p107d70 : Point := ⟨0x107d70,.none,pointers06⟩
def p107d73 : Point := ⟨0x107d73,.carry,pointers06⟩
def p107d77 : Point := ⟨0x107d77,.none,pointers06⟩
def p107d7a : Point := ⟨0x107d7a,.carry,pointers06⟩
def p107d7d : Point := ⟨0x107d7d,.carry,pointers06⟩
def p107d81 : Point := ⟨0x107d81,.carry,pointers06⟩
def p107d85 : Point := ⟨0x107d85,.none,pointers06⟩
def p107d88 : Point := ⟨0x107d88,.none,pointers06⟩
def p107d8c : Point := ⟨0x107d8c,.carry,pointers06⟩
def p107d90 : Point := ⟨0x107d90,.none,pointers06⟩
def p107d93 : Point := ⟨0x107d93,.none,pointers06⟩
def p107d96 : Point := ⟨0x107d96,.none,pointers06⟩
def p107d99 : Point := ⟨0x107d99,.carry,pointers06⟩
def p107d9c : Point := ⟨0x107d9c,.none,pointers06⟩
def p107d9f : Point := ⟨0x107d9f,.none,pointers06⟩
def p107da2 : Point := ⟨0x107da2,.none,pointers06⟩
def p107da5 : Point := ⟨0x107da5,.none,pointers06⟩
def p107da8 : Point := ⟨0x107da8,.none,pointers06⟩
def p107dab : Point := ⟨0x107dab,.carry,pointers06⟩
def p107daf : Point := ⟨0x107daf,.none,pointers06⟩
def p107db2 : Point := ⟨0x107db2,.none,pointers06⟩
def p107db5 : Point := ⟨0x107db5,.none,pointers06⟩
def p107db8 : Point := ⟨0x107db8,.none,pointers06⟩
def p107dbb : Point := ⟨0x107dbb,.none,pointers06⟩
def p107dbe : Point := ⟨0x107dbe,.carry,pointers06⟩
def p107dc2 : Point := ⟨0x107dc2,.none,pointers06⟩
def p107dc5 : Point := ⟨0x107dc5,.carry,pointers06⟩
def p107dc8 : Point := ⟨0x107dc8,.carry,pointers06⟩
def p107dcc : Point := ⟨0x107dcc,.carry,pointers06⟩
def p107dd0 : Point := ⟨0x107dd0,.none,pointers06⟩
def p107dd3 : Point := ⟨0x107dd3,.none,pointers06⟩
def p107dd7 : Point := ⟨0x107dd7,.carry,pointers05⟩
def p107ddb : Point := ⟨0x107ddb,.none,pointers05⟩
def p107dde : Point := ⟨0x107dde,.none,pointers05⟩
def p107de1 : Point := ⟨0x107de1,.none,pointers05⟩
def p107de4 : Point := ⟨0x107de4,.carry,pointers05⟩
def p107de7 : Point := ⟨0x107de7,.none,pointers05⟩
def p107dea : Point := ⟨0x107dea,.none,pointers05⟩
def p107ded : Point := ⟨0x107ded,.none,pointers05⟩
def p107df0 : Point := ⟨0x107df0,.none,pointers05⟩
def p107df3 : Point := ⟨0x107df3,.none,pointers05⟩
def p107df6 : Point := ⟨0x107df6,.carry,pointers05⟩
def p107dfa : Point := ⟨0x107dfa,.none,pointers05⟩
def p107dfd : Point := ⟨0x107dfd,.none,pointers05⟩
def p107e00 : Point := ⟨0x107e00,.none,pointers05⟩
def p107e03 : Point := ⟨0x107e03,.carry,pointers05⟩
def p107e07 : Point := ⟨0x107e07,.none,pointers05⟩
def p107e0a : Point := ⟨0x107e0a,.carry,pointers05⟩
def p107e0d : Point := ⟨0x107e0d,.carry,pointers05⟩
def p107e11 : Point := ⟨0x107e11,.carry,pointers05⟩
def p107e15 : Point := ⟨0x107e15,.none,pointers05⟩
def p107e18 : Point := ⟨0x107e18,.none,pointers05⟩
def p107e1c : Point := ⟨0x107e1c,.none,pointers05⟩
def p107e20 : Point := ⟨0x107e20,.none,pointers05⟩
def p107e24 : Point := ⟨0x107e24,.none,pointers00⟩
def p107e27 : Point := ⟨0x107e27,.none,pointers00⟩
def p107e28 : Point := ⟨0x107e28,.none,pointers01⟩
def p107e2a : Point := ⟨0x107e2a,.none,pointers02⟩
def p107e2c : Point := ⟨0x107e2c,.none,pointers03⟩
def p107e2e : Point := ⟨0x107e2e,.none,pointers04⟩
def p107e30 : Point := ⟨0x107e30,.none,pointers12⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Convert
