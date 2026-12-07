import ProvableZdr.Gate.Contracts.Cleanup.Prefix
import ProvableZdr.Gate.Contracts.Cleanup.Wake
import ProvableZdr.Gate.Frozen

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A valid, accepted expiry has no events. The frozen observer reads a zero
return from the parked parent, even if the child is still on the processor. -/
theorem deadline_expiry_call {s u : KernelState} {events : List Event} {task : Task}
    {entry : SyscallEntry} {timer : Sleep} {sec ns : Nat} {time : TimeState}
    (noKvm : VM.NoKvm s.external)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry (.sleep timer))
    (off : s.external.current ≠ some pid1) (fits : sec < 2^64)
    (sample : s.external.time.observe timer.deadline.clock ⟨BitVec.ofNat 64 sec, ns⟩ = some time)
    (due : timer.deadline.nanoseconds ≤ (TimeSpec.mk (BitVec.ofNat 64 sec) ns).toNanoseconds)
    (ran : Engine.step P s (.resume pid1 [.value sec, .value ns]) = .next u events) :
    let edge := Edge.mk s (.resume pid1 [.value sec, .value ns]) u events
    events = [] ∧ edge.call = some ⟨pid1, (Engine.syscallNumber entry.context).toNat,
      Engine.syscallArguments entry.context, some 0⟩ := by
  obtain ⟨parked, empty⟩ := Cleanup.pid1_sleep_expiry_parked noKvm found blocked off fits sample due ran
  refine ⟨empty, ?_⟩
  simp [Edge.call, found, blocked, parked, SyscallEntry.complete,
    Machine.ThreadContext.get, Machine.ThreadContext.set]

end ProvableZdr.Gate.Proof
