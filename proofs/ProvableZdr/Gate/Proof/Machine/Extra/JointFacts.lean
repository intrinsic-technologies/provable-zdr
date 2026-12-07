import ProvableZdr.Gate.Proof.Machine.Child
import ProvableZdr.Gate.LinuxLemmas.Pipe

/-! # Two `InvariantExtra` facts about the joint kernel

* `PipesInside`: no pipe has a read end held outside the model (`Pipe.externalReaders`,
  lean-x86). The gate boots with no inherited pipes, and `Pipe.create` inserts `{}`, so every
  pipe of the joint system has `externalReaders = 0`. It discharges the `O_DIRECT` packet gap in
  a pipe write pass (`ProvableZdr.Gate.FrameProofs.PipePass.directGap`).
* `ChildQueues`: every signal-queue entry of a pre-exec child, on its task and on its group, is PID
  1's `Info.unqueued SIGKILL`. It discharges `setresuid`'s queued-signal gap (lean-x86
  `Syscalls/Setresid.lean`, a real-ID change with a queued signal other than
  `Info.unqueued info.number`). The child also does not block SIGPIPE: its status write to a pipe
  without a reader sends SIGPIPE (`Tkill.send`), which an unblocked default action makes fatal
  (`SendSignal.prepare`'s `.fatal`) instead of queueing an entry. A forked child copies PID 1's
  mask, which is 0 (`Pid1Quiet`). -/

namespace ProvableZdr.Gate.Proof.Extra
open Spec Spec.Gate LinuxUser

/-- No pipe has a read end held outside the model. -/
def PipesInside (k : KernelData) : Prop :=
  ∀ id q, k.pipe? id = some q → q.externalReaders = 0

/-- Every queue entry of a live pre-exec child (a task other than PID 1, not exiting, whose
executable is not the engine, inode 4), private or of its group, is `Info.unqueued SIGKILL`, and the
child does not block SIGPIPE. An exiting engine has released its address space
(`childExecutable = none`) but keeps its queues until reaped, so the `exitWork = none` premise keeps
it out of scope. -/
def ChildQueues (s : KernelState) : Prop :=
  ∀ tid t, tid ≠ pid1 → childExecutable s tid ≠ some 4 → s.external.task? tid = some t →
    t.exitWork = none →
    (∀ i ∈ t.pendingSignals, i = Signal.Info.unqueued Signal.SIGKILL) ∧
    (∀ p, s.external.process? t.process = some p → ∀ i ∈ p.sharedPending,
      i = Signal.Info.unqueued Signal.SIGKILL) ∧
    Signal.member t.blockedSignals Signal.SIGPIPE = false

/-- No address space maps an ELF interpreter (`KernelData.interpreterMapped`). Every image of the
joint system is static: the gate's ELF (`LinuxLemmas.gate_static`) and the engine's
(`LinuxLemmas.Execve.program_static`), and a fork's `duplicate` keeps the parent's `interpreter`. It
discharges `OpenInterpreterNoGap` for PID 1's writable opens of `/dev/nsm` and `/m`
(the proofs package, `Musl.OpenNoGap`). -/
def NoInterpreter (k : KernelData) : Prop :=
  ∀ file, k.interpreterMapped file = false

theorem PipesInside.outside_false {k : KernelData} (inside : PipesInside k) (id : PipeId) :
    LinuxLemmas.Pipe.externalPipeReader k id = false :=
  LinuxLemmas.Pipe.externalPipeReader_of_zero (inside id)

/-- The queue shape `setresuid` checks: each entry is the unqueued form of its own number. -/
theorem ChildQueues.unqueued {s : KernelState} (queues : ChildQueues s) {tid t} (child : tid ≠ pid1)
    (gate : childExecutable s tid ≠ some 4) (found : s.external.task? tid = some t)
    (alive : t.exitWork = none) {p} (group : s.external.process? t.process = some p) :
    ∀ i ∈ t.pendingSignals ++ p.sharedPending, i = Signal.Info.unqueued i.number := by
  intro i mem
  obtain ⟨own, shared, _⟩ := queues tid t child gate found alive
  rcases List.mem_append.mp mem with m | m
  · obtain rfl := own i m; rfl
  · obtain rfl := shared p group i m; rfl

end ProvableZdr.Gate.Proof.Extra
