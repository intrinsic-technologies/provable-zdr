import ProvableZdr.Gate.Contracts.CallSetup.LiveFrames
import ProvableZdr.Gate.Proof.Machine.Defs

/-! # Live return slots for the invariant's own history

`callStack` is a function of the history, and two histories can reach one state, so the live
return slots are not a `MachineInv` field: a field is a predicate on the state alone, and
`FieldStep` shows it one predecessor.

The own-history fact is instead proved along the invariant's archived prefixes
(`liveFrames_history`), from one statement about a single edge, `LiveFramesStep`. -/

namespace ProvableZdr.Gate.Proof.Coverage
open Spec Spec.Gate LinuxUser CallSetup

/-- `LiveFrames` for the invariant's own history. -/
def Pid1LiveFramesOwn : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w → LiveFrames h s

end ProvableZdr.Gate.Proof.Coverage
