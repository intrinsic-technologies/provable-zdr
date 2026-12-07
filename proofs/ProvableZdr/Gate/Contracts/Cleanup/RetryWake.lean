import ProvableZdr.Gate.Contracts.Cleanup.Wake
import ProvableZdr.Gate.Contracts.Cleanup.Monitor
import ProvableZdr.Gate.Contracts.Cleanup.CallTrace

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- An accepted expiry for the saved relative retry request records zero
and advances the monitor to its next truncating open. It preserves every
attempt, emits no events and leaves the session output plan unchanged. -/
theorem pid1_retry_expiry {h s w u} (inv : Invariant installed h s w) {events}
    {t : Task} {entry : SyscallEntry} {sleep : Sleep} {sec ns : Nat} {time : TimeState}
    (found : s.external.task? pid1 = some t) (blocked : t.phase = .blocked entry (.sleep sleep))
    (off : s.external.current ≠ some pid1) (fits : sec < 2^64)
    (sample : s.external.time.observe sleep.deadline.clock ⟨BitVec.ofNat 64 sec,ns⟩ = some time)
    (due : sleep.deadline.nanoseconds ≤ (TimeSpec.mk (BitVec.ofNat 64 sec) ns).toNanoseconds)
    (step : Engine.step P s (.resume pid1 [.value sec,.value ns]) = .next u events)
    (phase : (monAt installed h).session.phase = .retryTruncate)
    (nr : Engine.syscallNumber entry.context = 230)
    (clock : (Engine.syscallArguments entry.context).arg1 = 1)
    (relative : (Engine.syscallArguments entry.context).arg2 = 0)
    (requested : timespec s (Engine.syscallArguments entry.context).arg3 = some (monAt installed h).retryRemaining) :
    let e := Edge.mk s (.resume pid1 [.value sec,.value ns]) u events
    let a := monAt installed h
    events = [] ∧ e.call = some ⟨pid1,230,Engine.syscallArguments entry.context,some 0⟩ ∧
      CleanupCallTrace h w e ∧ Pid1SignalsQuiet u.external ∧
      monAt installed (h ++ [e]) = { a with
        pos := a.pos + 1
        session := { a.session with phase := .truncating, actions := a.session.actions.push .truncateModel } } := by
  intro e a
  have safe := inv.endpoint.noKvm
  obtain ⟨parked,empty⟩ := pid1_sleep_expiry_parked safe found blocked off fits sample due step
  have log := pid1_sleep_expiry_nsmRequests safe found blocked off fits sample due step
  have call : e.call = some ⟨pid1,230,Engine.syscallArguments entry.context,some 0⟩ := by
    simp [e,Edge.call,found,blocked,parked,nr,SyscallEntry.complete,Machine.ThreadContext.get,Machine.ThreadContext.set]
  have silent : e.events.filterMap installed.vsock.output = [] := by simp [e,empty]
  have observed := observe_retry_wake phase silent (nsm_silent log) call clock relative requested
  refine ⟨empty,call,cleanup_call_trace inv call (by change 230 ∈ ([2,3,34,61,62,230] : List Nat); decide)
    silent log,inv.endpoint.pid1Quiet.resume_sleep safe found blocked off fits sample due step,?_⟩
  have snoc : monAt installed (h ++ [e]) = { observe installed a e with pos := a.pos + 1 } := by
    simp [a,monAt,monitor,List.foldl_append]
  rw [snoc,observed]

end ProvableZdr.Gate.Proof.Cleanup
