import ProvableZdr.Llama2c.Main.Exit.Observed
import ProvableZdr.Llama2c.Main.Exit.Terminal

namespace ProvableZdr.Llama2c.Main.Exit

open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition

/-- Every accepted answer to the pending zero-status exit either starts the
cleanup stages or publishes the launched process's exit immediately. -/
theorem exitReply {l : Launch} {x : State Img.image} {f site cont stack regs}
    (agree : Agrees Img.instrs.lifting x) (pending : PendingCall x l.tid f site cont stack regs)
    (number : callNumber regs = Syscalls.ExitGroup.number) (zero : (callArguments regs).arg1 = 0)
    (ready : ExitReady x.machine.external l.tid) (only : OnlyTask x.machine l.tid)
    (old : Safe l.initial x.machine l.tid l.ports)
    (owner : ∀ t, x.machine.external.task? l.tid = some t → t.process = l.tid.toProcessId)
    (answers : List Syscalls.Answer) :
    (∀ p ∈ Composition.callAt x.machine (.reply answers), CallOk l.tid p.1 p.2) ∧
    (Engine.step P x.machine (.reply answers) = .reject ∨
      (answers = [.yield] ∧ ∃ y : State Img.image,
        Engine.step P x.machine (.reply answers) = .next y.machine [] ∧ Agrees Img.instrs.lifting y ∧
        Safe l.initial y.machine l.tid l.ports ∧ ∃ (task : Task) (proc : LinuxUser.Process), proc.groupExit = none ∧
          StagedFrom y x.machine.external l.tid task proc (.exited 0) .enter) ∨
      (answers = [.value l.tid.val] ∧ ∃ final events,
        Engine.step P x.machine (.reply answers) = .next final events ∧
        ExitedAmong l.initial l.tid events ∧ Safe l.initial final l.tid l.ports ∧
        final.external.tasks.isEmpty = true)) := by
  refine ⟨exitCalls pending number zero answers, ?_⟩
  obtain ⟨task, proc, alone, fresh⟩ := ready.alone
  obtain ⟨t, entry, found, phase, _⟩ := pending.entry
  obtain rfl := Option.some.inj (alone.found.symm.trans found)
  have quiet := (ready.quiet.task pending.current alone.found).signals
  have classify := pending.reply_exitGroup_every agree ready.quiet number alone.found alone.group
    alone.alone ready.positive alone.robust alone.namespaceReady alone.children alone.modeled
    answers
  simp only [zero, fresh, Option.getD_none] at classify
  rcases classify with rejected | ⟨yielded, y, step, agrees, positions, start⟩ |
      ⟨value, y, step, _, _, kernel⟩
  · exact .inl (step_reject.mp rejected)
  · have stage := StagedFrom.start alone phase quiet start ⟨_, positions ▸ pending.position⟩
    exact .inr (.inl ⟨yielded, y, (step_next step).1, agrees, stagedSafe old stage, task, proc, fresh, stage⟩)
  · exact .inr (.inr ⟨value, y.machine, _, (step_next step).1, terminalEvent alone.found owner,
      terminalSafe (final := y.machine) (status := .exited 0) (proc := proc) old only alone.found phase quiet (by rw [kernel]; exact .refl _)⟩)

/-- No further syscall is recorded while the scheduled task is in an exit stage. -/
theorem stagedCalls {l : Launch} {x : State Img.image} {k task proc status stage}
    (h : StagedFrom x k l.tid task proc status stage) (answers : List Syscalls.Answer) :
    Composition.callAt x.machine (.reply answers) = [] := by
  obtain ⟨t, found, phase, _⟩ := h.staged.kernel.task
  rcases h.staged.kernel.current with idle | current
  · simp [Composition.callAt, Ladder.completedSyscall, idle]
  · simp [Composition.callAt, Ladder.completedSyscall, current, found, phase]

/-- Each accepted empty reply either reduces the remaining native stage count
or publishes the final event with the file, pipe and task observations. -/
theorem stagedReply {l : Launch} {s : KernelState} {x : State Img.image} {task proc stage}
    (agree : Agrees Img.instrs.lifting x) (h : StagedFrom x s.external l.tid task proc (.exited 0) stage)
    (fresh : proc.groupExit = none) (old : Safe l.initial s l.tid l.ports) (only : OnlyTask s l.tid)
    (owner : ∀ t, s.external.task? l.tid = some t → t.process = l.tid.toProcessId)
    (answers : List Syscalls.Answer) :
    Engine.step P x.machine (.reply answers) = .reject ∨
      (answers = [] ∧ ∃ (step' : ExitStep) (y : State Img.image), nextExitStep stage = some step' ∧
        exitStagesLeft (stagedWork proc (.exited 0) step') < exitStagesLeft (stagedWork proc (.exited 0) stage) ∧
        Engine.step P x.machine (.reply answers) = .next y.machine [] ∧
        Agrees Img.instrs.lifting y ∧ StagedFrom y s.external l.tid task proc (.exited 0) step' ∧
        Safe l.initial y.machine l.tid l.ports) ∨
      (answers = [] ∧ ∃ final events, Engine.step P x.machine (.reply answers) = .next final events ∧
        ExitedAmong l.initial l.tid events ∧ Safe l.initial final l.tid l.ports ∧ final.external.tasks.isEmpty = true) := by
  rcases h.every agree (.reply answers) with rejected | ⟨bad, _⟩ | ⟨eqn, next, fewer, y, step, _, after_⟩ |
      ⟨eqn, _, y, step, _, _, kernel⟩ | ⟨_, _, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩
  · exact .inl (step_reject.mp rejected)
  · cases bad
  · cases eqn
    exact .inr (.inl ⟨rfl, next, y, fewer, by have := exitStagesLeft_nextStep (proc := proc) (status := .exited 0) fewer; omega, (step_next step).1,
      agree.reply step, after_, stagedSafe old after_⟩)
  · cases eqn
    rw [fresh] at step
    obtain ⟨entry, phase⟩ := h.pending
    exact .inr (.inr ⟨rfl, y.machine, _, (step_next step).1, terminalEvent h.found owner,
      terminalSafe (final := y.machine) (status := .exited 0) (proc := proc) old only h.found phase h.quiet (by rw [kernel]; exact .refl _)⟩)
  · cases bad
  · cases bad
  · cases bad

end ProvableZdr.Llama2c.Main.Exit
