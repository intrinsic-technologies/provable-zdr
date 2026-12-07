import ProvableZdr.Gate.Proof.Machine.Quiet.StepSafe
import ProvableZdr.Gate.Proof.Machine.RunTrap
import ProvableZdr.Gate.Proof.MachineProcsRun

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserProofs VM

private theorem classified_syscall {tid : Tid} {s u : KernelState}
    (ran : Attempt.classify tid s = .syscall u) :
    ∃ t, u.external.task? tid = some t ∧ t.phase = .user := by
  unfold Attempt.classify at ran
  split at ran <;> try contradiction
  cases row : s.external.task? tid with
  | none => simp [row] at ran
  | some t =>
    simp only [row] at ran
    cases ph : t.phase <;> simp only [ph] at ran <;> try contradiction
    repeat' split at ran <;> try contradiction
    cases ran
    exact ⟨t, row, ph⟩

private theorem restarted_syscall (tid : Tid) (tsc : BitVec 64) (fault : Bool) (fuel : Nat)
    (s u : KernelState) (fail : Option Nat) (bits : List Bool)
    (found : Attempt.runRestarting P tid tsc fault fail (fun _ _ => {}) fuel bits s = .syscall u) :
    ∃ t, u.external.task? tid = some t ∧ t.phase = .user := by
  induction fuel generalizing s fail bits with
  | zero => rw [Attempt.runRestarting] at found; cases found
  | succ fuel ih =>
    rw [Attempt.runRestarting] at found
    split at found <;> try contradiction
    split at found <;> try contradiction
    rename_i after _
    cases classified : Attempt.classify tid after with
    | trap trap stopped =>
      rw [classified] at found
      dsimp only at found
      split at found
      · exact ih _ _ _ found
      · split at found <;> first | exact ih _ _ _ found | contradiction
    | syscall next =>
      rw [classified] at found
      cases found
      exact classified_syscall classified
    | _ => simp [classified] at found

/-- The instruction classifier only issues a syscall from a live user task.
Its validated address space still resolves after copy-on-write or stack growth. -/
theorem attempted_syscall_owner {s u : KernelState} {tid} (mi : MachineInv s) (inputs : StepInputs)
    (owner : KernelData.UserExecution s.external tid) (ran : Attempt.run P s owner inputs = .syscall u) :
    ∃ ref, u.external.userExecution? tid = some ref := by
  obtain ⟨child, facts⟩ := mi.procs
  obtain ⟨post, selected⟩ := facts.attempt ProvableZdr.Gate.FrameProofs.generatedPlatformFrame inputs owner (.inr (.inl ran))
  have row : ∃ task, u.external.task? tid = some task ∧ task.phase = .user := by
    unfold Attempt.run at ran
    split at ran
    · cases ran
    · exact restarted_syscall _ _ _ _ _ _ _ _ ran
  obtain ⟨task, hit, user⟩ := row
  have holds : task.holdsResources = true := by simp [Task.holdsResources, Task.exitWork, user]
  have valid := post.tasks
  unfold KernelData.tasksValid at valid
  have each := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 (tid,task)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hit)
  simp only [Bool.and_eq_true] at each
  have resources := each.1.1.1.1.2
  simp only [holds, Bool.not_true, Bool.false_or, Bool.and_eq_true] at resources
  have space := resources.1.1
  rw [Std.TreeMap.contains_eq_isSome_getElem?] at space
  obtain ⟨ref, atRef, _⟩ := userExecution?_of (selected.trans owner.selected) hit user
    (by simpa only [KernelData.space?, Std.TreeMap.get?_eq_getElem?] using space)
  exact ⟨ref, atRef⟩

/-- A modeled synchronous trap in the child takes its default disposition.
The live init task witnesses that this is a group exit with a peer. -/
theorem child_trap_safe {s u : KernelState} {tid i trap} (mi : MachineInv s)
    (owner : KernelData.UserExecution s.external tid) (child : tid ≠ pid1)
    (ran : Attempt.run P s owner i = .trap trap u) (ref : KernelData.TaskAt u.external tid)
    (covered : Signal.pastEndGap u.external ref.task trap = false)
    (recognized : ∃ signal, (if Signal.pastEndFault u.external ref.task trap then some Signal.SIGBUS
      else Signal.trapSignal trap u) = some signal) :
    SafeResult (Engine.trapped P u ref trap i.failingFrameGrowths) := by
  obtain ⟨_, groups, threads⟩ := Files.attempt_processes
    ProvableZdr.Gate.FrameProofs.generatedPlatformFrame i owner (.inr (.inr ⟨trap,ran⟩))
  obtain ⟨_, facts⟩ := mi.procs
  have found := Option.get_mem owner.present
  have after := Option.get_mem ref.present
  have id := threads tid
  rw [show u.external.task? tid = some ref.task from after,
    show s.external.task? tid = some owner.task from found] at id
  have same := Option.some.inj id
  obtain ⟨proc, was⟩ := Procs.row_process (t := owner.task) facts.tasks found
  have has : u.external.process? ref.task.process = some proc := by
    simpa only [KernelData.process?, groups, same] using was
  have other : ref.task.process ≠ .namespaceInit := by
    rw [same, facts.leaders tid owner.task found]
    intro eq
    apply child
    exact congrArg ProcessId.leaderTid eq
  obtain ⟨init, initAt, root, _, _⟩ := mi.pid1.pid1Process.task
  have live := threads pid1
  rw [initAt] at live
  obtain ⟨top, lookup, group⟩ := Option.map_eq_some_iff.mp live
  obtain ⟨signal, known⟩ := recognized
  have default_ := forcedHandler_of_disposition (task := ref.task) (mi.defaultActions _ _ was signal)
  obtain ⟨model, _, _, _⟩ := unhandled_child_trap ref trap _ has other
    (Procs.fatal_has_peer lookup (group.trans root) other)
    (by simp [ProcessId.requireNotGlobalInit, other]) covered known default_
  rw [model]
  trivial

/-- On a run turn, live instruction attempts account for the possible failures.
An issued syscall always resolves its caller and an unrepaired trap always resolves its task. -/
theorem run_safe_of_attempts {s : KernelState} (mi : MachineInv s) (inputs : StepInputs)
    (gaps : ∀ tid (owner : KernelData.UserExecution s.external tid) g,
      s.external.userExecution? tid = some owner → Attempt.run P s owner inputs = .gap g →
      g.isEnvironment = true)
    (traps : ∀ tid (owner : KernelData.UserExecution s.external tid) trap u
      (ref : KernelData.TaskAt u.external tid), s.external.userExecution? tid = some owner →
      Attempt.run P s owner inputs = .trap trap u → u.external.taskAt? tid = some ref →
      (tid = pid1 ∨ Signal.pastEndGap u.external ref.task trap = true ∨
        (if Signal.pastEndFault u.external ref.task trap then some Signal.SIGBUS
         else Signal.trapSignal trap u) = none) →
      SafeResult (Engine.trapped P u ref trap inputs.failingFrameGrowths)) :
    SafeResult (Engine.step P s (.run inputs)) := by
  obtain ⟨_, facts⟩ := mi.procs
  simp only [Engine.step, facts.noNotification, Option.isSome_none, Bool.and_false,
    Bool.false_eq_true, ite_false]
  cases who : s.external.current with
  | none => trivial
  | some tid =>
    simp only
    cases atOwner : s.external.userExecution? tid with
    | none => trivial
    | some owner =>
      simp only
      cases ran : Attempt.run P s owner inputs with
      | reject | completed => trivial
      | gap g => exact gaps tid owner g atOwner ran
      | syscall u =>
        obtain ⟨ref, has⟩ := attempted_syscall_owner mi inputs owner ran
        simp only
        rw [has]
        trivial
      | trap trap u =>
        obtain ⟨task, row, _⟩ := Procs.attempt_trap_phase inputs owner ran
        obtain ⟨ref, has, _⟩ := taskAt?_of_task? row
        simp only
        rw [has]
        have unusual := traps tid owner trap u ref atOwner ran has
        by_cases init : tid = pid1
        · exact unusual (.inl init)
        cases past : Signal.pastEndGap u.external ref.task trap with
        | true => exact unusual (.inr (.inl past))
        | false =>
          cases signal : (if Signal.pastEndFault u.external ref.task trap then some Signal.SIGBUS
            else Signal.trapSignal trap u) with
          | none => exact unusual (.inr (.inr signal))
          | some n => exact child_trap_safe mi owner init ran ref past ⟨n,signal⟩

end ProvableZdr.Gate.Proof.Quiet
