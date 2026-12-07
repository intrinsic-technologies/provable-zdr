import ProvableZdr.Gate.Proof.MachineProcsTask
import ProvableZdr.Gate.Proof.MachineProcsNotifications
import LinuxUserProofs.Process.SleepFrame
import ProvableZdr.Gate.Contracts.Cleanup.TimerPacket

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs TwoProcessFrame

inductive RetryPhase (valid : Wait → Bool) : Task.Phase → Prop where
  | blocked (entry wait) : valid wait = true → GateWait wait → RetryPhase valid (.blocked entry wait)
  | calling (entry) : RetryPhase valid (.syscall entry)
  | parked (context) : RetryPhase valid (.parked context)
  | interrupted (entry code) : RetryPhase valid (.interrupted entry code)
  /-- lean-x86's recorder rewrites the current task's row without checking its phase, so a
  returned value may meet any live phase. These hold no wait and no exit work either. -/
  | user : RetryPhase valid .user
  | trapped (trap) : RetryPhase valid (.trapped trap)
  | starting (context address) : RetryPhase valid (.starting context address)

private theorem blocked_valid {k : KernelData} {tid t entry wait} (valid : k.tasksValid = true)
    (found : k.task? tid = some t) (phase : t.phase = .blocked entry wait) : k.taskWaitValid wait = true := by
  have member : (tid, t) ∈ k.tasks.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 (tid, t) member
  simpa only [phase] using (Bool.and_eq_true_iff.mp row).2

/-- Any task that is neither exiting nor finishing an `execve` is in a retry phase. -/
theorem RetryPhase.of_live {k : KernelData} {tid t child} (old : Facts k child)
    (found : k.task? tid = some t) (notExec : t.phase ≠ .exec) (live : t.exitWork = none) :
    RetryPhase k.taskWaitValid t.phase := by
  cases ph : t.phase with
  | user => exact .user
  | parked context => exact .parked context
  | syscall entry => exact .calling entry
  | blocked entry wait => exact .blocked entry wait (blocked_valid old.tasks found ph) (old.waits tid t entry wait found ph)
  | interrupted entry code => exact .interrupted entry code
  | trapped trap => exact .trapped trap
  | starting context address => exact .starting context address
  | exiting work => simp [Task.exitWork, ph] at live
  | exec => exact absurd ph notExec

theorem offcurrent_phase {k : KernelData} {tid t child} (old : Facts k child)
    (found : k.task? tid = some t) (off : k.current ≠ some tid)
    (before : RetryPhase k.taskWaitValid t.phase) {phase : Task.Phase} (after : RetryPhase k.taskWaitValid phase)
    (restartBlock : Option Wait := t.restartBlock) :
    Facts (k.setTask tid {t with phase, restartBlock}) child := by
  let next := {t with phase, restartBlock}
  let u := k.setTask tid next
  have selected {key : Tid} (curr : k.current = some key) : u.task? key = k.task? key := by
    have ne : tid ≠ key := by rintro rfl; exact off curr
    simp [u,task?_setTask,ne]
  have currentTask : u.currentTask? = k.currentTask? := by
    unfold KernelData.currentTask?
    change k.current.bind u.task? = _
    cases curr : k.current with
    | none => rfl
    | some key => exact selected curr
  have only (id pid) : u.onlyThread id pid = k.onlyThread id pid := all_rows_set found next _ rfl
  have sameExec : (next.phase == .exec) = (t.phase == .exec) := by
    generalize was : t.phase = ph at before ⊢
    cases before <;> cases after <;> rfl
  have exec (key : Tid) : (u.task? key).any (·.phase == .exec) = (k.task? key).any (·.phase == .exec) := by
    simp only [u,task?_setTask]
    split
    · rename_i eq
      subst key
      simp only [found,Option.any_some]
      exact sameExec
    · rfl
  refine ⟨set_existing old.domain found _,?_,(set_groups found (next := next) rfl).trans old.groups,?_,
    old.parents.of_processes rfl,leaders_set old.leaders (show next.process = tid.toProcessId from old.leaders tid t found),
    old.noNotification,old.initParent.of_processes rfl, ?_⟩
  · have bound : u.current.all (fun x => u.tasks.contains x) = k.current.all (fun x => k.tasks.contains x) := by
      change k.current.all _ = _
      cases curr : k.current with
      | none => rfl
      | some key =>
        have ne : tid ≠ key := by rintro rfl; exact off curr
        simp [u,KernelData.setTask,Std.TreeMap.contains_insert,ne]
    have running : u.current.all (fun x => (u.task? x).all fun t => t.phase != .exec || u.onlyThread x t.process) =
        k.current.all (fun x => (k.task? x).all fun t => t.phase != .exec || k.onlyThread x t.process) := by
      change k.current.all _ = _
      cases curr : k.current with
      | none => rfl
      | some key => simp only [Option.all_some,selected curr,only]
    apply Eq.trans _ old.tasks
    change u.tasksValid = k.tasksValid
    unfold KernelData.tasksValid
    simp only [bound,running,currentTask,exec]
    apply congrArg (fun b => _ && b)
    apply all_rows_set found next
    generalize was : t.phase = ph at before
    have waits : u.taskWaitValid = k.taskWaitValid := rfl
    cases before <;> cases after <;>
      simp [next, Task.holdsResources, Task.exitWork, was, waits, *] <;> rfl
  · intro pending lookup number
    have curr : k.current = some pid1 := pending.selected
    have sourceTask : k.task? pid1 = some pending.task :=
      (selected curr).symm.trans (Option.get_mem pending.present)
    have phaseEq : pending.task.phase.syscallEntry? = some pending.entry := Option.get_mem pending.pending
    have saved : pending.task.phase = .syscall pending.entry := by
      cases ph : pending.task.phase <;> simp_all [Task.Phase.syscallEntry?]
    obtain ⟨call,atCall,_,eq⟩ := pendingSyscall?_of curr sourceTask saved
    exact set_existing (old.fork call atCall (eq ▸ number)) found next

  · apply old.waits.setTask
    intro e w blocked
    change phase = .blocked e w at blocked
    cases after <;> cases blocked <;> assumption

private theorem retry_return {k : KernelData} {tid t entry wait child phase} (old : Facts k child)
    (found : k.task? tid = some t) (blocked : t.phase = .blocked entry wait)
    (off : k.current ≠ some tid) (dest : RetryPhase k.taskWaitValid phase) (restartBlock : Option Wait := t.restartBlock) :
    Facts ((k.setTask tid {t with phase := .syscall entry}).setTask tid {t with phase, restartBlock}) child := by
  let caller := k.setTask tid {t with phase := .syscall entry}
  have mid : Facts caller child := offcurrent_phase old found off (blocked ▸ RetryPhase.blocked entry wait
    (blocked_valid old.tasks found blocked) (old.waits tid t entry wait found blocked)) (.calling entry)
  have row : caller.task? tid = some {t with phase := .syscall entry} := by simp [caller,task?_setTask]
  exact offcurrent_phase mid row off (.calling entry) dest restartBlock

/-- The recorder parks or interrupts the owner of any valid gate wait after restoring the selection. -/
theorem retry_record_rows {k : KernelData} {tid t entry wait child phase}
    (old : Facts k child) (found : k.task? tid = some t) (blocked : t.phase = .blocked entry wait)
    (off : k.current ≠ some tid) (restartBlock : Option Wait)
    (dest : (∃ ctx, phase = .parked ctx) ∨ ∃ code, phase = .interrupted entry code) :
    Facts ((k.setTask tid {t with phase := .syscall entry}).setTask tid {t with phase, restartBlock}) child := by
  rcases dest with ⟨ctx, rfl⟩ | ⟨code, rfl⟩
  · exact retry_return old found blocked off (.parked ctx) restartBlock
  · exact retry_return old found blocked off (.interrupted entry code) restartBlock

/-- Recording a sleep result parks or interrupts the task. The kernel may also
install the relative timer as the task's restart block. -/
theorem sleep_record_rows {k : KernelData} {tid t entry sleep child phase}
    (old : Facts k child) (found : k.task? tid = some t) (blocked : t.phase = .blocked entry (.sleep sleep))
    (off : k.current ≠ some tid) (restartBlock : Option Wait)
    (dest : (∃ ctx, phase = .parked ctx) ∨ ∃ code, phase = .interrupted entry code) :
    Facts ((k.setTask tid {t with phase := .syscall entry}).setTask tid {t with phase, restartBlock}) child :=
  retry_record_rows old found blocked off restartBlock dest

/-- A signalled pause clears its wait and retains the interrupted call.
The resumed TID is off the CPU once the decision restores the old selection. -/
theorem pause_interrupt_rows {k : KernelData} {tid t entry child} (old : Facts k child)
    (found : k.task? tid = some t) (blocked : t.phase = .blocked entry .pause)
    (off : k.current ≠ some tid) :
    Facts (afterSleepInterrupt k tid t entry) child := by
  let caller := k.setTask tid {t with phase := .syscall entry}
  have mid : Facts caller child :=
    offcurrent_phase old found off (blocked ▸ RetryPhase.blocked entry .pause rfl trivial) (.calling entry)
  have row : caller.task? tid = some {t with phase := .syscall entry} := by simp [caller, task?_setTask]
  exact offcurrent_phase mid row off (.calling entry) (.interrupted entry .ERESTARTNOHAND)

/-- The process tables survive parking an expired sleeper at the observed time. -/
theorem sleep_expiry_rows {k : KernelData} {child tid t entry sleep} (time : TimeState)
    (old : Facts k child) (found : k.task? tid = some t)
    (blocked : t.phase = .blocked entry (.sleep sleep)) (off : k.current ≠ some tid) :
    Facts (afterSleep k tid t entry time) child := by
  have parked := retry_return old found blocked off (.parked (entry.complete 0))
  exact ⟨parked.domain.of_domains (fun _ mem => mem) (fun _ mem => mem),parked.tasks,parked.groups,
    parked.fork.of_tables rfl rfl rfl,parked.parents.of_processes rfl,parked.leaders.of_tables rfl,
    parked.noNotification, parked.initParent.of_processes rfl, parked.waits.of_tasks rfl⟩

/-- Expiry restores the old selection and parks the sleeping task. Both validity
checks still hold when the other process owns the processor. -/
theorem sleep_expiry_facts {s u : KernelState} {child tid t entry sleep sec ns time events}
    (old : ReachedFacts s.external child) (found : s.external.task? tid = some t)
    (blocked : t.phase = .blocked entry (.sleep sleep)) (off : s.external.current ≠ some tid)
    (range : sec < 2^64) (observed : s.external.time.observe sleep.deadline.clock ⟨BitVec.ofNat 64 sec,ns⟩ = some time)
    (due : sleep.deadline.nanoseconds ≤ (TimeSpec.mk (BitVec.ofNat 64 sec) ns).toNanoseconds)
    (noKvm : VM.NoKvm s.external) (step : Engine.step P s (.resume tid [.value sec,.value ns]) = .next u events) :
    ReachedFacts u.external child := by
  obtain ⟨rfl,_⟩ := sleep_resume_frame found blocked off range observed due noKvm step
  exact ⟨sleep_expiry_rows time old.toFacts found blocked off, old.noNotification⟩

/-- The validity check excludes a blocked task from the current slot. -/
theorem blocked_off_current {k : KernelData} {tid t entry wait}
    (valid : k.tasksValid = true) (found : k.task? tid = some t) (blocked : t.phase = .blocked entry wait) :
    k.current ≠ some tid := by
  intro curr
  simp [KernelData.tasksValid,KernelData.currentTask?,curr,found,blocked] at valid

/-- Acceptance supplies the timer packet for either sleep mode of PID 1. -/
theorem pid1_sleep_facts {s u : KernelState} {child t entry sleep answers es}
    (old : ReachedFacts s.external child) (quiet : Cleanup.Pid1SignalsQuiet s.external)
    (noKvm : VM.NoKvm s.external) (found : s.external.task? pid1 = some t)
    (blocked : t.phase = .blocked entry (.sleep sleep))
    (step : Engine.step P s (.resume pid1 answers) = .next u es) : ReachedFacts u.external child := by
  have off := blocked_off_current old.tasks found blocked
  obtain ⟨sec,ns,time,rfl,range,observed,due⟩ :=
    Cleanup.pid1_sleep_resume_packet noKvm found blocked off (quiet.not_pending found) step
  exact sleep_expiry_facts old found blocked off range observed due noKvm step

end ProvableZdr.Gate.Proof.Procs
