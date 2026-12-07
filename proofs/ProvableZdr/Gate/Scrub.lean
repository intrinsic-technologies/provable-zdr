import ProvableZdr.Gate.Frozen
import X86Proofs.Lift.Rep

namespace ProvableZdr.Gate
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift

/-- Loop-entry constants for the byte stores in wipe_images and gate_stop. -/
inductive ByteScrub
  | p256 | hkdf | aes | terminal
  deriving DecidableEq

def ByteScrub.pc : ByteScrub → BitVec 64
  | .p256 => 0x40005a | .hkdf => 0x40006d | .aes => 0x400080 | .terminal => 0x4000a7

def ByteScrub.dst : ByteScrub → BitVec 64
  | .p256 => 0x300000 | .hkdf => 0x22000000 | .aes => 0x32000000 | .terminal => 0x408000

def ByteScrub.count : ByteScrub → Nat
  | .p256 => 0x11000 | .hkdf | .aes => 4096 | .terminal => 0x14c728

end ProvableZdr.Gate
