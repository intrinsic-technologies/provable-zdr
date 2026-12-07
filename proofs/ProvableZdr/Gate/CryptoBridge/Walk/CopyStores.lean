import ProvableZdr.Gate.CryptoBridge.Walk.CopyIterations
import ProvableZdr.Gate.CryptoBridge.Walk.BlockRegistration
import X86Proofs.Lift.Lockstep

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open P256.Proofs.Common.Memory.Copy P256.Proofs.Common.Instructions
attribute [local instance] bodyBindings

/-- The three distinct REP instructions in the measured memcpy. -/
inductive CopySite where | headBytes | words | tailBytes

def CopySite.pc : CopySite → BitVec 64
  | .headBytes => 0x11c947 | .words => 0x11c953 | .tailBytes => 0x11c95c

def CopySite.width : CopySite → Nat
  | .headBytes | .tailBytes => 1 | .words => 8

def CopySite.length : CopySite → Nat
  | .headBytes | .tailBytes => 2 | .words => 3

def CopySite.loop (site : CopySite) (s : RamState) (count : Nat) : Prop :=
  match site with
  | .words => RepMovsqAny.ReadyRepLoop 0x48 s count
  | .headBytes | .tailBytes => Movsb.ReadyRepMovsbLoop s count

end ProvableZdr.Gate.CryptoBridge.P256Body
