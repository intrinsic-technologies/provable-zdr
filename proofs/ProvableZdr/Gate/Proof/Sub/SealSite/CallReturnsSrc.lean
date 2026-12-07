import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSteps
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseZeroSrc

/-! # `Plain.CallReturns` at a state with source facts

`Plain.callReturns_holds` (`DeadlineLaunchSource.lean`) proves `CallReturns` with `arrival_call`
(`ReleaseMachine.lean`) on the engine's parts from `parts_of_inv`. A step lemma of the history
induction has only the source facts of its own history, so `callReturnsAt` asks for them at the
edge's source and uses `ZeroSrc.arrival_call` (`ReleaseZeroSrc.lean`), the same proof on
`SourceFacts`: PID 1's pending call comes from `taskPhases` on the source facts, and the blocked
resume from `blocked_resume` there. -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUser.Machine

/-- `CallReturns` at a state with source facts: a call PID 1 carries returns to user mode only on
PID 1's own reply or resume edge. -/
def CallReturnsAt : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {d : Decision} {u : KernelState} {es : List Event}
    {task : Task} {entry : SyscallEntry} {ctx : ThreadContext}, Invariant installed h s w →
    SourceFacts h s → Engine.step P s d = .next u es → s.external.task? pid1 = some task →
    Coverage.Carries task.phase entry → Control.scrubContext u = some ctx →
    ∃ c, (Edge.mk s d u es).call = some c ∧ c.tid = pid1

/-- `callReturns_holds` on the source facts (`ZeroSrc.arrival_call`). -/
theorem callReturnsAt : CallReturnsAt := by
  intro h s w d u es task entry ctx inv src run found carries shown
  exact ZeroSrc.arrival_call (y := ⟨s, d, u, es⟩) inv src run found carries shown

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
