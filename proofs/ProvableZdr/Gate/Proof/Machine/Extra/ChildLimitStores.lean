import ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitPrep
import ProvableZdr.Gate.Proof.Machine.Extra.ChildPostRun
import LinuxUserProofs.Musl.WrapperCompose

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs Census

/-- The two stack stores preceding each limit pair's LEA. RLIMIT_CORE
stores the high word first. -/
def LimitCall.storePc : LimitCall → Bool → Nat
  | .stack,false => 0x4044fb | .stack,true => 0x404507
  | .core,false => 0x40452e | .core,true => 0x40453a
  | .nofile,false => 0x404561 | .nofile,true => 0x40456d
  | .addressSpace,false => 0x40459e | .addressSpace,true => 0x4045a6
  | .data,false => 0x4045d3 | .data,true => 0x4045db

def LimitCall.storeOffset (c : LimitCall) (second : Bool) : BitVec 64 :=
  match c,second with
  | .core,false => 0x1e8 | .core,true => 0x1e0
  | _,false => 0x1e0 | _,true => 0x1e8

end ProvableZdr.Gate.Proof.Extra.ChildTrack
