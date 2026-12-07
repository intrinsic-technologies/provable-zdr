import LinuxUserProofs.Step.Execution
import ProvableZdr.Gate.Contracts.Coverage.KernelFrame
import ProvableZdr.Gate.Contracts.Launch.ExecHistory
import ProvableZdr.Gate.Contracts.Reply.PipeWrite
import ProvableZdr.Gate.Proof.Crypto.History
import ProvableZdr.Gate.Proof.Machine.Pid1PhaseDefs
import X86Proofs.Refine.Regions

namespace ProvableZdr.Gate.Proof.Coverage
open Spec Spec.Gate LinuxUser CallSetup

/-- The RET case of the census: the word a gate RET pops is a saved continuation. It needs the
top live frame at the invariant's own history (`Pid1RetTopOwn`) and
`GateArrival.of_ret`. -/
def RetTransfer : Prop :=
  ∀ {h : List Edge} {w : Cursor} {e : Edge} {target : BitVec 64} {i : StepInputs},
    Invariant installed h e.before w → MachineInv e.before →
    Engine.step P e.before e.decision = .next e.after e.events → e.decision = .run i →
    Control.selected e.before → Pid1Phase.RetSuccessor e.before →
    parentAt e.after target → GateArrival e target

end ProvableZdr.Gate.Proof.Coverage
