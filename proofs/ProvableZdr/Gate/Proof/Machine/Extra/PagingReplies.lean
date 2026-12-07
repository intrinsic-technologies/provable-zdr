import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationReplyArgs
import ProvableZdr.Gate.Proof.Files.Dispatch

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Memory

/-- On a non-engine reply the saved number belongs to PID 1 if the child census excludes it. -/
theorem pid1_of_reply_number {s : KernelState} {answers tid} (mi : MachineInv s)
    (turn : engineTurn s (.reply answers) = false) (current : s.external.current = some tid)
    (call : KernelData.PendingSyscall s.external tid)
    (outside : (Engine.syscallNumber call.entry.context).toNat ∉ childGateNumbers) : tid = pid1 := by
  apply Classical.byContradiction
  intro child
  have gate : childExecutable s tid ≠ some 4 := by
    intro engine
    unfold childExecutable at engine
    simp [engineTurn, actor, current, child, engine] at turn
  exact outside (mi.childCalls.gate.pending tid child call gate).allowed

/-- The saved issue fixes the arguments of PID 1's paging probe for every reply packet. -/
theorem paging_reply_stop {h s w answers stop} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (call : KernelData.PendingSyscall s.external pid1)
    (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 9)
    (ran : Syscalls.execute s.external 9 (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .error stop) : Boot.QuietStop stop := by
  have args := Sub.ExecIsolation.IsolationProof.pid1MmapArguments_of_source inv src call pending nr
  obtain ⟨selected, found, _⟩ := pendingSyscall_lookup call
  have caller : s.external.currentTask? = some call.task := by
    simp [KernelData.currentTask?, selected, found]
  have layout := inv.endpoint.refined.machine.images
  obtain ⟨_, _, _, space, _, vm, _⟩ := layout.source
  have memory : s.external.currentSpace? = some space := by
    simp [KernelData.currentSpace?, caller, layout.taskSpace call.task found, vm]
  exact pagingStopped caller memory src.machine.pid1.noKvm args ran

/-- A successful paging reply leaves the caller pending and returns an ordinary errno. -/
theorem paging_reply_direct {h s w answers r} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (call : KernelData.PendingSyscall s.external pid1)
    (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 9)
    (ran : Syscalls.execute s.external 9 (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r) : replySafe.Direct pid1 r := by
  have args : Mmap.Arguments.decode (Engine.syscallArguments call.entry.context) = Boot.pagingProbe :=
    Sub.ExecIsolation.IsolationProof.pid1MmapArguments_of_source inv src call pending nr
  have which : catalog.lookup (9 : BitVec 64) = some (Handler.returning
      fun raw => Mmap.execute (Mmap.Arguments.decode raw)) := rfl
  obtain ⟨v, last, space, post, body, returns, sweep, kernel⟩ := Files.dispatch_return which ran
  rw [args] at body
  obtain ⟨_, rfl, normal, same⟩ := Boot.paging_handler_errno body
  have noKvm : VM.NoKvm last.kernel := same ▸ src.machine.pid1.noKvm
  have release := VM.releaseUnheld_run_of_allKvmReferenced space last noKvm.allKvmReferenced
  change Kvm.releaseUnheld space last = .ok ((), post) at sweep
  obtain rfl := (Prod.mk.inj (Except.ok.inj (sweep.symm.trans release))).2
  have unchanged : r.kernel = s.external := kernel.trans same
  obtain ⟨_, found, _⟩ := pendingSyscall_lookup call
  unfold replySafe.Direct
  rw [returns, unchanged]
  exact ⟨normal, call, pending, src.machine.pid1.pid1Quiet.not_pending found,
    src.extra.prefixRest.noNotify _ _ found⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop
