import ProvableZdr.Gate.Census.All

namespace ProvableZdr.Gate.Proof.Census.Prov
open CallSetup

/-- Calls transfer to the target now. Their continuation is saved for a
later return. Syscall continuations are restored by a kernel decision. -/
inductive Flow where
  | next (targets : List Nat)
  | call (target continuation : Nat)
  | ret
  | syscall (continuation : Nat)
  | invalid
  deriving DecidableEq, Repr, Inhabited

def flowOf (pc : Nat) : StepKind → Flow
  | .sys => .syscall (pc + 2)
  | .ord _ (.fall dest) => .next [dest.toNat]
  | .ord _ (.branch dest fall) => .next (dest.toNat :: fall.toList.map BitVec.toNat)
  | .ord _ (.rep dest) => .next [pc, dest.toNat]
  | .ord _ (.switch j) => .next ((List.range j.count).map fun k =>
      (rodataTarget (j.offset + 8*k)).toNat)
  | .ord (.callPush len) (.callDirect dest) | .ord (.callPush len) (.callIndirect dest) =>
      .call dest.toNat (pc + len)
  | .ord .retPop .ret => .ret
  | _ => .invalid

/-- RET has no static destination. Its dynamic obligation is discharged from
the live return slot. Every saved continuation is checked at the call site. -/
def Flow.closedAt (rank : Nat → Option Nat) (pc : Nat) : Flow → Bool
  | .next targets => !targets.isEmpty && targets.all ReleasePC.reached
  | .call target cont => (ReleasePC.reached cont || (rank target).isSome) &&
      (ReleasePC.reached target || ReleasePC.cryptoCalls.contains (pc, target, cont))
  | .syscall cont => ReleasePC.reached cont
  | .ret => true
  | .invalid => false

end ProvableZdr.Gate.Proof.Census.Prov
