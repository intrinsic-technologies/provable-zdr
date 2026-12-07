import ProvableZdr.Gate.Contracts.Cleanup.Signals
import ProvableZdr.Gate.Contracts.Cleanup.SignalState
import LinuxUserProofs.VM.Reply

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

private theorem pause_execute {k : KernelData} {c : KernelData.PendingSyscall k pid1}
    (args : RawArguments) (answers : List Answer) (cpu : CpuInfo)
    (phase : c.task.phase = .syscall c.entry) :
    Syscalls.execute k 34 args answers cpu =
      if answers.isEmpty then .ok ⟨.blocked, k.setTask pid1 {c.task with phase := .blocked c.entry .pause}, []⟩
      else .error (.input .extra) := by
  have found : k.task? pid1 = some c.task := Option.get_mem c.present
  have action : catalog.lookup 34 = some (fun _ => Pause.execute) := by kernel_rfl
  unfold Syscalls.execute
  rw [action]
  simp [runOutcome, withDriverReleaseOnReturn, Pause.execute, block, getSyscallEntry,
    modifyCurrentTask, getCurrentTask, getCurrent, KernelData.currentTask?, c.selected, found, phase,
    setKernel, modifyKernel, StateT.run, get, getThe, MonadStateOf.get, StateT.get,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, bind, StateT.bind, Except.bind, pure,
    StateT.pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- The trace observes mapped memory through PID 1's task even when the task is parked. -/
theorem pid1_memory_frame {s u : KernelState} {before after : Task}
    (first : s.external.task? pid1 = some before) (last : u.external.task? pid1 = some after)
    (space : after.space = before.space) (spaces : u.external.spaces = s.external.spaces)
    (backing : u.external.backing = s.external.backing) (addr len : Nat) :
    memory u pid1 addr len = memory s pid1 addr len := by
  simp only [memory, last, first, bind, Option.bind, space, KernelData.space?, spaces, backing]

/-- On entry to a blocking pause only PID 1's task record and the scheduler's
current selection may change. In particular the descriptor table ID is retained. -/
structure PauseFrame (s u : KernelState) (before after : Task) : Prop where
  kernel : u.external = {s.external with tasks := u.external.tasks, current := none}
  peer : ∀ tid, tid ≠ pid1 → u.external.task? tid = s.external.task? tid
  space : after.space = before.space
  files : after.fileTable = before.fileTable
  process : after.process = before.process
  seccomp : after.seccompFilters = before.seccompFilters

/-- The complete PID 1 pause decision. It takes exactly the empty reply packet.
The pending entry remains attached to the blocked wait and its task is descheduled. -/
theorem pid1_pause_reply_frame {s : KernelState} {c : KernelData.PendingSyscall s.external pid1}
    (quiet : Pid1SignalsQuiet s.external) (caller : s.external.pendingSyscall? pid1 = some c)
    (nr : Engine.syscallNumber c.entry.context = 34) (allow : Engine.seccompVerdict s.external c = .allow)
    (answers : List Answer) :
    match answers with
    | _ :: _ => Engine.step P s (.reply answers) = .reject
    | [] => ∃ u t, Engine.step P s (.reply []) = .next u [] ∧
      u.external.current = none ∧ u.external.task? pid1 = some t ∧ t.phase = .blocked c.entry .pause ∧
      Pid1SignalsQuiet u.external ∧ (∀ packet, Engine.step P u (.resume pid1 packet) = .reject) ∧
      (∀ addr len, memory u pid1 addr len = memory s pid1 addr len) ∧ PauseFrame s u c.task t := by
  have found : s.external.task? pid1 = some c.task := Option.get_mem c.present
  have phase : c.task.phase = .syscall c.entry := by
    have pending := c.pending
    change c.task.phase.syscallEntry?.isSome = true at pending
    cases eq : c.task.phase <;> simp [eq, Task.Phase.syscallEntry?] at pending
    simp [KernelData.PendingSyscall.entry, eq, Task.Phase.syscallEntry?]
  let stopped := {c.task with phase := .blocked c.entry .pause}
  let k := s.external.setTask pid1 stopped
  have stoppedAt : k.task? pid1 = some stopped := by simp [k,task?_setTask]
  have areas : Rseq.areasKept s.external k = true := VM.areasKept_of_memory rfl rfl
  have q : Pid1SignalsQuiet k := quiet.setPhase found _
  have dispatch (a : List Answer) := pause_execute (c := c) (Engine.syscallArguments c.entry.context)
    a (Engine.cpuInfo P) phase
  cases answers with
  | cons hd tl =>
    simp only [Engine.step, c.selected, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false, caller, Engine.replySyscall, allow, nr, dispatch]
    rfl
  | nil =>
    have dyn : Engine.step P s (.reply []) =
        Engine.completeSyscall P s pid1 ⟨.blocked,k,[]⟩ := by
      simp only [Engine.step, c.selected, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false, caller, Engine.replySyscall, allow, nr, dispatch]
      rfl
    rw [dyn]
    simp only [Engine.completeSyscall, Rseq.guardTransition, areas, ↓reduceIte, stoppedAt]
    have cur : k.current = some pid1 := c.selected
    by_cases exec : k.pendingExecs.contains pid1 = true
    · simp [exec, cur]
      refine ⟨_, stoppedAt, rfl, q.of_tables rfl rfl, ?_, pid1_memory_frame found stoppedAt rfl rfl rfl,
        ⟨rfl,?_,rfl,rfl,rfl,rfl⟩⟩
      · intro packet
        exact pid1_pause_reject_resume packet stoppedAt rfl (by change (none : Option Tid) ≠ some pid1; decide) (q.not_pending stoppedAt)
      · intro tid other
        change (s.external.setTask pid1 stopped).task? tid = _
        simp [task?_setTask,Ne.symm other]
    · simp [exec, cur, stopped]
      let t := Rseq.scheduleRefresh stopped
      have next : (Rseq.scheduleRefreshFor k pid1).task? pid1 = some t := by
        simp [t, Rseq.scheduleRefreshFor, KernelData.modifyTask, KernelData.task?] at stoppedAt ⊢
        simp [stoppedAt]
      have keep : Pid1SignalsQuiet (Rseq.scheduleRefreshFor k pid1) := by
        constructor
        · intro task h
          rw [next] at h
          cases h
          exact q.task stopped stoppedAt
        · exact q.group
      refine ⟨t, next, rfl, keep.of_tables rfl rfl, ?_, pid1_memory_frame found next rfl rfl rfl,
        ⟨rfl,?_,rfl,rfl,rfl,rfl⟩⟩
      · intro packet
        exact pid1_pause_reject_resume packet next rfl (by change (none : Option Tid) ≠ some pid1; decide) (keep.not_pending next)

      · intro tid other
        change (Rseq.scheduleRefreshFor k pid1).task? tid = _
        simp [Rseq.scheduleRefreshFor,k,task?_modifyTask,task?_setTask,Ne.symm other]

/-- The complete PID 1 pause decision. It takes exactly the empty reply packet.
The pending entry remains attached to the blocked wait and its task is descheduled. -/
theorem pid1_pause_reply_memory {s : KernelState} {c : KernelData.PendingSyscall s.external pid1}
    (quiet : Pid1SignalsQuiet s.external) (caller : s.external.pendingSyscall? pid1 = some c)
    (nr : Engine.syscallNumber c.entry.context = 34) (allow : Engine.seccompVerdict s.external c = .allow)
    (answers : List Answer) :
    match answers with
    | _ :: _ => Engine.step P s (.reply answers) = .reject
    | [] => ∃ u t, Engine.step P s (.reply []) = .next u [] ∧
      u.external.current = none ∧ u.external.task? pid1 = some t ∧ t.phase = .blocked c.entry .pause ∧
      Pid1SignalsQuiet u.external ∧ (∀ packet, Engine.step P u (.resume pid1 packet) = .reject) ∧
      ∀ addr len, memory u pid1 addr len = memory s pid1 addr len := by
  cases answers with
  | cons head tail => exact pid1_pause_reply_frame quiet caller nr allow (head :: tail)
  | nil =>
    obtain ⟨u,t,step,off,found,phase,q,reply,mem,_⟩ := pid1_pause_reply_frame quiet caller nr allow []
    exact ⟨u,t,step,off,found,phase,q,reply,mem⟩

/-- The complete PID 1 pause decision. It takes exactly the empty reply packet.
The pending entry remains attached to the blocked wait and its task is descheduled. -/
theorem pid1_pause_reply {s : KernelState} {c : KernelData.PendingSyscall s.external pid1}
    (quiet : Pid1SignalsQuiet s.external) (caller : s.external.pendingSyscall? pid1 = some c)
    (nr : Engine.syscallNumber c.entry.context = 34) (allow : Engine.seccompVerdict s.external c = .allow)
    (answers : List Answer) :
    match answers with
    | _ :: _ => Engine.step P s (.reply answers) = .reject
    | [] => ∃ u t, Engine.step P s (.reply []) = .next u [] ∧
      u.external.current = none ∧ u.external.task? pid1 = some t ∧ t.phase = .blocked c.entry .pause ∧
      Pid1SignalsQuiet u.external ∧ (∀ packet, Engine.step P u (.resume pid1 packet) = .reject) := by
  cases answers with
  | cons a rest => exact pid1_pause_reply_memory quiet caller nr allow (a :: rest)
  | nil =>
    obtain ⟨u,t,step,off,found,phase,keep,packets,_⟩ := pid1_pause_reply_memory quiet caller nr allow []
    exact ⟨u,t,step,off,found,phase,keep,packets⟩

end ProvableZdr.Gate.Proof.Cleanup
