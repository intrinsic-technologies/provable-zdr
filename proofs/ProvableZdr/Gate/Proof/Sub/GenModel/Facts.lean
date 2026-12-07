import ProvableZdr.Gate.Proof.Sub.GenModel.ControlFrame
import ProvableZdr.Gate.Proof.Sub.GenModel.TrapRetry
import ProvableZdr.Spec.Basic

/-!
# Facts about the pinned generated CPU model

The two unary facts about the generated step (`X86.Machine.step` under the LinuxUser hooks of the
profile `P`) that the engine replay takes as parameters. Both hold with no premise.

* `trapRetryUser`: a step from user mode with no pending event that traps the selected user task
  ends in user mode with no pending event (`TrapRetryUser`, lean-x86-proofs
  `Process/GeneratedStep.lean`).
* `generatedControlFrame`: a step from a processor that is ready to step and has the loader's
  controls keeps those controls, read under any thread context (`GeneratedControlFrame`,
  lean-x86-proofs `Process/ProfileControls.lean`).

The proofs walk the generated step's definitions (`FrameStep`, `TrapStep`) with the walker of
`Walk.lean`, a copy of lean-x86-proofs' `LinuxUserProofs.Generated.Walk` extended with the frame and
trap modes. The kernel checks every generated proof term.
-/

namespace ProvableZdr.Gate.Proof.Sub.GenModel

open LinuxUser LinuxUser.Machine LinuxUserProofs.EngineProjection ProvableZdr.Spec

/-- `TrapRetryUser` for the profile, at every task, timestamp and page-fault present bit. -/
theorem trapRetryUser_at (tid : Tid) (tsc : BitVec 64) (present : Bool) :
    TrapRetryUser P tid tsc present :=
  LinuxUserProofs.Generated.Trap.trapRetryUser tid tsc present

/-- `TrapRetryUser` for the profile at the inputs of a run decision. -/
theorem trapRetryUser (tid : Tid) (i : StepInputs) :
    TrapRetryUser P tid i.tsc i.pageFaultPresent :=
  trapRetryUser_at tid i.tsc i.pageFaultPresent

end ProvableZdr.Gate.Proof.Sub.GenModel
