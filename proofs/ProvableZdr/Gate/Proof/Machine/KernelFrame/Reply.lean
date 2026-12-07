import ProvableZdr.Gate.Proof.Machine.KernelFrame.WriterLimits
import ProvableZdr.Gate.Proof.Machine.KernelFrame.StartBytes
import ProvableZdr.Gate.Proof.Invariant.TimerMeasuredReply
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Devices
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Notify
import ProvableZdr.Gate.Proof.Files.MetadataSyscalls
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Storage
import ProvableZdr.Gate.Proof.Files.OpenTables
import ProvableZdr.Gate.Proof.Machine.ForkRows
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers
import ProvableZdr.Gate.Proof.Machine.StartFields
import ProvableZdr.Gate.Proof.Files.ExecReturn
import ProvableZdr.Gate.Proof.Files.BlockedReply

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The transition after the syscall handler has decided its outcome. -/
structure Completion (k u : KernelData) : Prop where
  rows : ScheduleRows.Kept k u
  child : ChildKept k u
  stored : (∀ id t, k.task? id = some t → t.rseq = none) → Stored k u
  files : Files.CopyFrame k u

theorem completion {s u : KernelState} {tid es} {r : Syscalls.Result} (ready : Files.DeliveryReady r.kernel)
    (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Completion r.kernel u.external := by
  refine ⟨ScheduleRows.complete ready noRestore done_, ChildKept.complete ready noRestore done_,
    fun inactive => completion_storage ready inactive noRestore done_, ?_⟩
  cases out : r.outcome with
  | returns val => exact Files.default_complete_frame out ready done_
  | executes ip sp => exact Files.exec_complete_frame out ready done_
  | restores ctx fp => exact (noRestore ctx fp out).elim
  | blocked => exact Files.stopped_complete_frame (.inl out) done_
  | exits => exact Files.stopped_complete_frame (.inr out) done_

theorem pending_census {s tid} (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid) :
    (Engine.syscallNumber call.entry.context).toNat ∈ childReplyNumbers := by
  by_cases parent : tid = pid1
  · subst tid
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    obtain ⟨_, _, regs⟩ := mi.pid1Ctx.pending found phase
    exact pid1_reply_census _ regs.1.allowed
  · exact child_reply_census _ (mi.childCalls.pending_number parent call)

theorem fork_unregistered {s : KernelState} {u : KernelData} (fork : ForkRows.Frame s.external u)
    (old : NoRseq s) : NoRseq {s with external := u} := by
  cases fork with
  | unchanged => exact old
  | @allocated u id parent child group newGroup other found _ _ rows =>
    intro q task hit
    change u.task? q = some task at hit
    rw [rows.task?_eq] at hit
    split at hit
    · cases hit; exact rows.rseq.trans (old pid1 parent found)
    · split at hit
      · obtain ⟨v, was, rfl⟩ := Option.map_eq_some_iff.mp hit
        exact old q v was
      · exact old q task hit

theorem handler_unregistered {s : KernelState} {tid answers} {r : Syscalls.Result}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    NoRseq {s with external := r.kernel} := by
  rcases child_reply_census_split _ (pending_census mi call) with common | dev | special
  · have safe := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
    exact mi.childCalls.rseq.of_replied
      (Handlers.closed safe mi.sockets (callerTargets mi call) (ioctlSite mi call) common ran).1.replied
  · exact (devices dev ran).1.unregistered mi.childCalls.rseq mi.sockets
  · simp only [openReplyNumbers, List.mem_cons, List.not_mem_nil, or_false] at special
    rcases special with op | fork | exec | group
    · rw [show Engine.syscallNumber call.entry.context = 2 from BitVec.eq_of_toNat_eq op] at ran
      have same := (Files.open_dispatch_task_contexts ran).1
      exact fun id t row => mi.childCalls.rseq id t (by simpa only [KernelData.task?, same] using row)
    · exact fork_unregistered (ForkRows.pending mi call (BitVec.eq_of_toNat_eq fork) ran).1 mi.childCalls.rseq
    · exact (childExecveFilesFilters mi call (BitVec.eq_of_toNat_eq exec) ran).1.1.rseq
    · exact mi.childCalls.rseq.of_departs (childExitGroupDeparts mi call (BitVec.eq_of_toNat_eq group) ran).1

/-- Every measured handler completes without changing its resulting storage or resource limits. -/
theorem handler_storage_all {s u : KernelState} {tid es answers} {r : Syscalls.Result} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Stored r.kernel u.external
    := by
  obtain ⟨⟨_, ready, noRestore⟩, _⟩ := handlerKept mi pending ran
  exact completion_storage ready (handler_unregistered mi call ran) noRestore done_

theorem handler_timers {s u : KernelState} {tid answers r es} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) (after : Completion r.kernel u.external) :
    Timerfd.NoTimerfd u.external := by
  by_cases lifetime : Engine.syscallNumber call.entry.context = 59 ∨ Engine.syscallNumber call.entry.context = 231
  · apply Timerfd.NoTimerfd.of_kept_files _ after.child.files
    rcases lifetime with exec | ex
    · exact mi.timers.of_kept_files (childExecveFiles mi call exec ran).1.2.2
    · exact mi.timers.of_kept_files (childExitGroupDeparts mi call ex ran).1.files
  · exact Timerfd.pending_except_exec_exit mi call (not_or.mp lifetime) ran done_

theorem handler_completion_gateByte {s u : KernelState} {answers r tid es} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) (addr : Nat) :
    Control.gateByte u addr = Control.gateByte {s with external := r.kernel} addr := by
  obtain ⟨⟨_, ready, quiet⟩, _⟩ := handlerKept mi pending ran
  have after := completion ready quiet done_
  exact (after.stored (handler_unregistered mi call ran)).gateByte after.rows after.child addr

/-- The selected operation and the rows before and after its completion. -/
inductive Reply (s u : KernelState) (answers : List Syscalls.Answer) (es : List Event) : Prop where
  | syscall {tid} (call : KernelData.PendingSyscall s.external tid) (r : Syscalls.Result)
      (pending : s.external.pendingSyscall? tid = some call)
      (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
      (done_ : Engine.completeSyscall P s tid r = .next u es)
      (allowed : (Engine.syscallNumber call.entry.context).toNat ∈ childReplyNumbers)
      (kept : Coverage.Kept s.external r.kernel) (ready : Files.DeliveryReady r.kernel)
      (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp)
      (init : tid = pid1 → ∀ ip sp, r.outcome ≠ .executes ip sp)
      (common : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers →
        Handled s.external r.kernel)
      (fork : Engine.syscallNumber call.entry.context = 57 → ForkRows.Frame s.external r.kernel)
      (openRows : Engine.syscallNumber call.entry.context = 2 → r.kernel.tasks = s.external.tasks ∧
        r.kernel.processes = s.external.processes)
      (ordinaryStorage : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers ∨
        Engine.syscallNumber call.entry.context = 2 → Stored r.kernel u.external)
      (devices : (Engine.syscallNumber call.entry.context).toNat ∈ fieldReplyNumbers →
        Device (Engine.syscallNumber call.entry.context) (Engine.syscallArguments call.entry.context) s.external r.kernel)
      (metadata : (Engine.syscallNumber call.entry.context).toNat ≠ 2 → Files.MetaWalk.Meta7Kept s.external r.kernel)
      (writerSettings : (Engine.syscallNumber call.entry.context).toNat ∈ writerLimitCalls → WriterReady u.external)
      (stored : Stored r.kernel u.external) (timers : Timerfd.NoTimerfd u.external)
      (exec : Engine.syscallNumber call.entry.context = 59 → FilesKept s.external r.kernel)
      (exitGroup : Engine.syscallNumber call.entry.context = 231 → Departs s.external r.kernel)
      (after : Completion r.kernel u.external)
  | exit {tid task work} (r : Syscalls.Result) (current : s.external.current = some tid)
      (found : s.external.task? tid = some task) (phase : task.phase = .exiting work)
      (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
      (done_ : Engine.completeSyscall P s tid r = .next u es) (stage : Departs s.external r.kernel)
      (release : work.stage = .release → ExitRelease s.external u.external tid task work)
      (notify : work.stage = .notify → ExitNotify s.external u.external tid task)
      (stored : Stored r.kernel u.external) (timers : Timerfd.NoTimerfd u.external)
      (outcome : Walk.NoRestore r.outcome) (after : Completion r.kernel u.external)
  | start {tid task ctx addr r} (current : s.external.current = some tid)
      (found : s.external.task? tid = some task) (phase : task.phase = .starting ctx addr)
      (ran : Syscalls.run s.external answers (Syscalls.Clone.start addr) (Engine.cpuInfo P) = .ok r)
      (done_ : Engine.deliverSignals P {ctx.installUser s with
        external := r.kernel.modifyTask tid fun t => {t with phase := .user}} tid r.events = .next u es)
      (stores : StartAt s.external r.kernel addr)
      (noStore : addr = 0 → ∀ a, Control.gateByte u a = Control.gateByte s a) (started : Handled s.external r.kernel)
      (tasks : r.kernel.tasks = s.external.tasks) (groups : r.kernel.processes = s.external.processes)
      (stored : Stored r.kernel u.external) (timers : Timerfd.NoTimerfd u.external)
      (rows : ScheduleRows.Kept s.external u.external)

theorem reply {s u answers es} (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) : Reply s u answers es := by
  obtain ⟨_, facts⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  rcases reply_cases mi.seccomp step with ⟨_, _, notify, _⟩ | ⟨tid, current, cases⟩
  · simp [KernelData.notifyParent, facts.noNotification] at notify
  rcases cases with ⟨call, r, pending, ran, done_⟩ | ⟨task, work, r, found, phase, ran, done_⟩ |
      ⟨task, _, found, phase, _, _⟩ | ⟨task, ctx, addr, r, found, phase, ran, done_⟩
  · obtain ⟨⟨kept, readyR, quiet⟩, init⟩ := handlerKept mi pending ran
    have after := completion readyR quiet done_
    refine .syscall call r pending ran done_ (pending_census mi call) kept readyR quiet init ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (handler_timers mi call ran done_ after) ?_ ?_ after
    · intro member
      exact (Handlers.closed ready mi.sockets (callerTargets mi call) (ioctlSite mi call) member ran).1
    · exact fun nr => (ForkRows.pending mi call nr ran).1
    · intro nr
      obtain ⟨tasks, _, _, groups, _⟩ := Files.open_dispatch_process_tables (nr ▸ ran)
      exact ⟨tasks, groups⟩
    · exact fun _ => handler_storage_all mi call pending ran done_
    · exact fun member => (devices member ran).1
    · intro other
      exact (Files.dispatch_nonOpen_gate_reply (pending_census mi call) other mi.pid1.noKvm
        (by simpa using ran)).1
    · exact fun member => (handler_writer_ready mi call member ran).transport (handler_storage_all mi call pending ran done_).writer
    · exact completion_storage readyR (handler_unregistered mi call ran) quiet done_
    · exact fun nr => (childExecveFiles mi call nr ran).1.2.2
    · exact fun nr => (childExitGroupDeparts mi call nr ran).1
  · obtain ⟨stage, out⟩ := childExitDeparts mi current found phase ran
    have after := completion (stage.ready ready) out.1 done_
    exact .exit r current found phase ran done_ stage
      (fun release => by
        obtain ⟨out, frame⟩ := exit_release_result mi.pid1.noKvm mi.sockets current found release ran
        rw [completed_exit out done_]
        exact frame)
      (fun notify => by
        obtain ⟨exited, frame⟩ := exit_notify_result mi current found phase notify ran
        rw [completed_exit exited done_]
        exact frame)
      (after.stored (mi.childCalls.rseq.of_departs (u := {s with external := r.kernel}) stage)) ((mi.timers.of_kept_files stage.files).of_kept_files after.child.files) out after
  · exact (noExecPhase mi found phase).elim
  · obtain ⟨tasks, groups⟩ := StartFields.tables ran
    have handled := Walk.run_action (Walk.cloneStart addr) ran
    refine .start current found phase ran done_ (start_at ran) (fun zero => by
      subst addr
      exact start_zero_gateByte mi current ran done_) handled tasks groups ?_ (Timerfd.timers_start mi ran done_) (StartFields.completed mi found phase ran done_)
    apply (show Stored r.kernel (r.kernel.modifyTask tid fun t => {t with phase := .user}) from ⟨rfl, fun _ => rfl⟩).trans
      (delivery_storage ((handled.started tid).2 ready) _ done_)
    intro t row
    change (r.kernel.modifyTask tid _).task? tid = some t at row
    rw [task?_modifyTask, ite_eq_left rfl] at row
    obtain ⟨b, hit, rfl⟩ := Option.map_eq_some_iff.mp row
    exact mi.childCalls.rseq tid b (by simpa only [KernelData.task?, tasks] using hit)

theorem Reply.timers {s u answers es} (frame : Reply s u answers es) : Timerfd.NoTimerfd u.external := by
  cases frame <;> assumption

end ProvableZdr.Gate.Proof.KernelFrame
