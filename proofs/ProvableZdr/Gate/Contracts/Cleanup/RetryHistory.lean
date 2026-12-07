import ProvableZdr.Gate.Contracts.Cleanup.TimerPacket
import ProvableZdr.Gate.Contracts.Cleanup.RetryWake
import ProvableZdr.Gate.Contracts.Cleanup.History

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A due timer packet for the one-second retry, identified by its saved syscall entry. -/
structure RetryExpiry (e : Edge) where
  task : Task
  entry : SyscallEntry
  sleep : Sleep
  sec : Nat
  ns : Nat
  time : TimeState
  decision : e.decision = .resume pid1 [.value sec,.value ns]
  found : e.before.external.task? pid1 = some task
  blocked : task.phase = .blocked entry (.sleep sleep)
  off : e.before.external.current ≠ some pid1
  fits : sec < 2^64
  sample : e.before.external.time.observe sleep.deadline.clock ⟨BitVec.ofNat 64 sec,ns⟩ = some time
  due : sleep.deadline.nanoseconds ≤ (TimeSpec.mk (BitVec.ofNat 64 sec) ns).toNanoseconds
  nr : Engine.syscallNumber entry.context = 230
  clock : (Engine.syscallArguments entry.context).arg1 = 1
  relative : (Engine.syscallArguments entry.context).arg2 = 0
  requested : timespec e.before (Engine.syscallArguments entry.context).arg3 = some 1000000000

/-- Recover the retry packet from the accepted resume and the saved request.
The engine supplies the sample, deadline comparison and absence of extra answers. -/
theorem RetryExpiry.of_resume {h s w u answers events task entry sleep}
    (inv : Invariant installed h s w) (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.sleep sleep)) (off : s.external.current ≠ some pid1)
    (step : Engine.step P s (.resume pid1 answers) = .next u events)
    (nr : Engine.syscallNumber entry.context = 230)
    (clock : (Engine.syscallArguments entry.context).arg1 = 1)
    (relative : (Engine.syscallArguments entry.context).arg2 = 0)
    (requested : timespec s (Engine.syscallArguments entry.context).arg3 = some 1000000000) :
    Nonempty (RetryExpiry ⟨s,.resume pid1 answers,u,events⟩) := by
  obtain ⟨sec,ns,time,rfl,fits,sample,due⟩ := pid1_sleep_resume_packet inv.endpoint.noKvm
    found blocked off (inv.endpoint.pid1Quiet.not_pending found) step
  exact ⟨⟨task,entry,sleep,sec,ns,time,rfl,found,blocked,off,fits,sample,due,nr,clock,relative,requested⟩⟩

/-- Each label is determined by observations of the edge. The expiry label
requires the saved timer and its clock sample, even if many tasks ran while waiting. -/
inductive RetryObservation : Phase → Edge → Phase → List Action → Prop
  | quiet {p e} (silent : e.events.filterMap installed.vsock.output = [])
      (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
      (call : e.call = none ∨ ∃ args, e.call = some ⟨pid1,230,args,none⟩) :
      RetryObservation p e p []
  | failed {e args n} (silent : e.events.filterMap installed.vsock.output = [])
      (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
      (call : e.call = some ⟨pid1,2,args,some n⟩) (flags : args.arg2 = 0x80201)
      (name : memory e.before pid1 args.arg1.toNat 3 = some ("/m".toUTF8.push 0))
      (neg : n < 0) (retry : n ≠ -2) :
      RetryObservation .truncating e .retryTruncate [.sleepFor 1000]
  | sleepError {e args n} (silent : e.events.filterMap installed.vsock.output = [])
      (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
      (call : e.call = some ⟨pid1,230,args,some n⟩) (clock : args.arg1 = 1) (relative : args.arg2 = 0)
      (time : timespec e.before args.arg3 = some 1000000000) (negative : n < 0) (ordinary : n ≠ -4) :
      RetryObservation .retryTruncate e .retryTruncate []
  | expiry {e} (packet : RetryExpiry e) : RetryObservation .retryTruncate e .truncating [.truncateModel]
  | finished {e args n} (silent : e.events.filterMap installed.vsock.output = [])
      (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
      (call : e.call = some ⟨pid1,2,args,some n⟩) (flags : args.arg2 = 0x80201)
      (name : memory e.before pid1 args.arg1.toNat 3 = some ("/m".toUTF8.push 0))
      (done : n = -2 ∨ (0 ≤ n ∧ ∃ pages, e.after.external.fileSystem.contents.get? 7 = some (.known 0 pages))) :
      RetryObservation .truncating e .paused [.wipe,.pause]

end ProvableZdr.Gate.Proof.Cleanup
