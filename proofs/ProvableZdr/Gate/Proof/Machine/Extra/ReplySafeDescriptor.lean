import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafePipe
import ProvableZdr.Gate.Proof.Machine.Extra.ChildDelivery

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

/-- The caller row that the engine checks after a blocking descriptor operation. -/
theorem blockedDescriptor {r : Result} {tid task entry wait} (out : r.outcome = .blocked)
    (selected : r.kernel.current = some tid) (row : r.kernel.task? tid = some task)
    (phase : task.phase = .blocked entry wait) : replySafe.Direct tid r := by
  simp only [replySafe.Direct, out]
  exact ⟨selected, .inr ⟨task, entry, wait, row, phase⟩⟩

/-- Replacing a descriptor keeps the child's signal queues, process and peer.
Signal delivery after the ordinary return can begin the child's exit. -/
theorem childDescriptorReturn {h s tid r v} (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (out : r.outcome = .returns v) (normal : Errno.restartCode? v = none)
    (selected : r.kernel.current = some tid) (tasks : r.kernel.tasks = s.external.tasks)
    (groups : r.kernel.processes = s.external.processes) :
    Quiet.SafeResult (Engine.completeSyscall P s tid r) := by
  obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
  obtain ⟨_, facts⟩ := src.machine.procs
  obtain ⟨proc, group⟩ := Procs.row_process facts.tasks found
  obtain ⟨parent, peer, parentId, _⟩ := src.machine.pid1.pid1Process.task
  have row : r.kernel.task? tid = some call.task := by simpa only [KernelData.task?, tasks] using found
  have owner : call.task.process ≠ .namespaceInit := by
    rw [facts.leaders _ _ found]
    exact fun eq => child (congrArg ProcessId.leaderTid eq)
  obtain ⟨next, pending, same, _⟩ := pendingSyscall?_of selected row phase
  simp only [Engine.completeSyscall, Rseq.guardTransition, Quiet.areasKept_of_source src.machine.childCalls.rseq,
    ite_true, out, normal, Option.isSome_none, Bool.false_eq_true, ite_false, pending]
  let ret := Engine.resumeSyscall {s with external := r.kernel} next (Engine.returnFromSyscall next.entry v)
  let resumed := {next.task with phase := .user}
  have after : ret.external.task? tid = some resumed := by simp [ret, resumed, Engine.resumeSyscall, task?_setTask]
  change Quiet.SafeResult (Engine.deliverSignals P ret tid r.events)
  apply childDelivery after (proc := proc)
  · change r.kernel.process? next.task.process = some proc
    simpa only [same, KernelData.process?, groups] using group
  · change next.task.rseqNotify = false
    exact same ▸ src.extra.prefixRest.noNotify _ _ found
  · change next.task.process ≠ _
    exact same ▸ owner
  · have other : ret.external.task? pid1 = some parent := by
      have before : r.kernel.task? pid1 = some parent := by simpa only [KernelData.task?, tasks] using peer
      simpa only [ret, Engine.resumeSyscall, task?_setTask, ite_eq_right child] using before
    rw [other]
    exact congrArg some parentId
  · exact src.machine.defaultActions _ _ group
  · intro i queued
    apply src.extra.stop.signals tid call.task proc found group
    exact queued.imp (fun inside => by simpa only [resumed, same] using inside) id

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
