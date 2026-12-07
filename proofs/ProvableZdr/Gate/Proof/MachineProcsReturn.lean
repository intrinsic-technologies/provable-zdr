import ProvableZdr.Gate.Proof.MachineProcsTask
import ProvableZdr.Gate.Proof.MachineProcsNotifications
import LinuxUserProofs.VM.Reply

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The kernel may have just created a child while the parent's fork still
occupies its task row. The pending-fork guard holds again as soon as the
caller returns to user mode. -/
theorem returned_facts {k : KernelData} {tid child} (call : KernelData.PendingSyscall k tid)
    (domain : ProcessDomain k child) (tasks : k.tasksValid = true) (groups : k.processesValid = true)
    (parents : ChildParents k) (leaders : TaskLeaders k) (clear : k.notifyingChild = none)
    (initParent : InitParent k) (waits : GateWaits k) :
    ReachedFacts (k.setTask tid {call.task with phase := .user}) child := by
  have found : k.task? tid = some call.task := Option.get_mem call.present
  have saved : call.task.phase.syscallEntry? = some call.entry := Option.get_mem call.pending
  have phase : call.task.phase = .syscall call.entry := by
    cases ph : call.task.phase <;> simp_all [Task.Phase.syscallEntry?]
  let next := {call.task with phase := Task.Phase.user}
  let u := k.setTask tid next
  refine ⟨⟨set_existing domain found _,(return_tasks call.selected found phase).trans tasks,
    (phase_groups found .user).trans groups,?_,parents.of_processes rfl,
    leaders_set leaders (show next.process = tid.toProcessId from leaders tid call.task found),clear,
    initParent.of_processes rfl, waits.setTask _ _ (fun _ _ h => by cases h)⟩,clear⟩
  intro pending _ _
  have cur : u.current = some tid := call.selected
  obtain rfl : tid = pid1 := Option.some.inj (cur.symm.trans pending.selected)
  have row : u.task? pid1 = some next := by simp [u,task?_setTask]
  have same : pending.task = next := Option.some.inj ((Option.get_mem pending.present).symm.trans row)
  have entry : pending.task.phase.syscallEntry? = some pending.entry := Option.get_mem pending.pending
  rw [same] at entry
  contradiction

/-- Accepted completion of a quiet syscall transports the post-handler tables
to the actual user successor. This includes a fork with its child already
allocated in the handler kernel. -/
theorem complete_return_facts {s u : KernelState} {r : Syscalls.Result} {tid value es child}
    (outcome : r.outcome = .returns value) (call : KernelData.PendingSyscall r.kernel tid)
    (pending : r.kernel.pendingSyscall? tid = some call)
    (quiet : call.task.signalPending = false) (refresh : call.task.rseqNotify = false)
    (domain : ProcessDomain r.kernel child) (tasks : r.kernel.tasksValid = true)
    (groups : r.kernel.processesValid = true) (parents : ChildParents r.kernel)
    (leaders : TaskLeaders r.kernel) (clear : r.kernel.notifyingChild = none)
    (initParent : InitParent r.kernel) (waits : GateWaits r.kernel)
    (completed : Engine.completeSyscall P s tid r = .next u es) : ReachedFacts u.external child := by
  simp only [Engine.completeSyscall,Rseq.guardTransition,outcome,pending] at completed
  split at completed <;> try contradiction
  split at completed <;> try contradiction
  -- A restart code is a gap on lean-x86, whether or not it is an unsignalled clone restart.
  have gapNe : ∀ (c : Bool) a b,
      (if c = true then Step.Result.gap a else Step.Result.gap b) ≠ Step.Result.next u es := by
    intro c a b; cases c <;> simp
  all_goals try exact absurd completed (gapNe _ _ _)
  let ret := Engine.resumeSyscall {s with external := r.kernel} call (Engine.returnFromSyscall call.entry value)
  have row : ret.external.task? tid = some {call.task with phase := .user} := by
    simp [ret,Engine.resumeSyscall,task?_setTask]
  change Engine.deliverSignals P ret tid r.events = .next u es at completed
  have noSignal : ({call.task with phase := .user} : Task).signalPending = false := quiet
  rw [VM.deliverSignals_quiet (s := ret) (t := tid) (by simp [row,noSignal])
    (by simp [row,refresh]) r.events none] at completed
  have eq : ret = u := (Step.Result.next.inj completed).1
  rw [← eq]
  exact returned_facts call domain tasks groups parents leaders clear initParent waits

/-- A quiet returning handler that leaves the kernel unchanged preserves the
full reached field at the actual reply decision, including failed calls. -/
theorem unchanged_reply_facts {s u : KernelState} {tid child answers value log es}
    (old : ReachedFacts s.external child) (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call) (allow : Engine.seccompVerdict s.external call = .allow)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) =
      .ok ⟨.returns value,s.external,log⟩)
    (quiet : call.task.signalPending = false) (refresh : call.task.rseqNotify = false)
    (step : Engine.step P s (.reply answers) = .next u es) : ReachedFacts u.external child := by
  simp only [Engine.step,call.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,
    ite_false,pending,Engine.replySyscall,allow,ran] at step
  exact complete_return_facts (r := ⟨.returns value,s.external,log⟩) rfl call pending quiet refresh
    old.domain old.tasks old.groups old.parents old.leaders old.noNotification old.initParent old.waits step

end ProvableZdr.Gate.Proof.Procs
