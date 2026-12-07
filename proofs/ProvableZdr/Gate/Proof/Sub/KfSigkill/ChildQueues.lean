import ProvableZdr.Gate.Proof.Sub.KfSigkill.ChildQueuesWrite

/-! # `Extra.ChildQueues` across one accepted edge

The assembly of `ChildQueuesStep.childQueues_step_of` from its three per-handler families:
* `HandlerQueues`: `ChildQueuesOwner.handlerQueues_of` (the catalog's `handler_q`, and the pre-exec
  caller's own queue and mask for every gate call), with the `write` case
  `ChildQueuesWrite.writeOwner`;
* `ForkQueues`: `ChildQueuesHandlers.forkQueues` (the added task copies PID 1's mask, 0);
* `ResumeQueues`: `ChildQueuesResume.resumeQueues_of` (every body, and the pre-exec task's own queue
  and mask), with the pipe write retry `ChildQueuesWrite.resumeWriteOwner`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

namespace ChildQueues

/-- `Extra.ChildQueues` across one accepted edge. -/
theorem childQueues_step {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : Extra.ChildQueues s) (target : MachineInv u) (accepted : Engine.step P s d = .next u es) :
    Extra.ChildQueues u :=
  childQueues_step_of (handlerQueues_of writeOwner) forkQueues (resumeQueues_of resumeWriteOwner) inv src old
    target accepted

end ChildQueues

end ProvableZdr.Gate.Proof.KfSigkill
