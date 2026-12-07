import ProvableZdr.Gate.Proof.Machine.Quiet.RestMachine
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1

/-!
The exit state across a scheduling decision for PID 1 and across an instruction of PID 1.

PID 1 has no exit work, a live thread group and no pending signal. A scheduling decision for it
therefore takes neither the staged-exit nor the fatal-delivery branch of `Engine.schedule`, and
the signal delivery that follows the installed context is the identity. What the decision does
change is the selected task, the parked context of the outgoing task and PID 1's own phase. So it
emits no event and keeps the process table and every task's exit work (`switch_in_exits`).

An instruction of PID 1 does not trap (`Fields.Pid1.pid1NoTrap`). The generated step with its
repairs keeps the process table and the signal view of every task
(`Files.GeneratedPlatformFrame.signalFrame`), and the arrival at `SYSCALL` only saves PID 1's
entry. So it emits no event and keeps the same (`run_pid1_exits`).
-/

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The process table and every task's exit work are kept. -/
structure ExitsKept (k u : KernelData) : Prop where
  processes : u.processes = k.processes
  work : ∀ tid, (u.task? tid).bind Task.exitWork = (k.task? tid).bind Task.exitWork

theorem ExitsKept.refl (k : KernelData) : ExitsKept k k := ⟨rfl, fun _ => rfl⟩

theorem ExitsKept.current {k u : KernelData} (kept : ExitsKept k u) (current : Option Tid) :
    ExitsKept k {u with current} := ⟨kept.processes, kept.work⟩

theorem ExitsKept.set {k u : KernelData} (kept : ExitsKept k u) (tid : Tid) (task : Task)
    (same : task.exitWork = (k.task? tid).bind Task.exitWork) : ExitsKept k (u.setTask tid task) := by
  refine ⟨kept.processes, ?_⟩
  intro other
  rw [task?_setTask]
  split
  · subst other
    exact same
  · exact kept.work _

private def switchPost (k : KernelData) : Step.Result → Prop
  | .next u es => es = [] ∧ ExitsKept k u.external
  | _ => True

set_option maxHeartbeats 1200000 in
private theorem switch_post {s : KernelState} (mi : MachineInv s) :
    switchPost s.external (Engine.schedule P s pid1) := by
  obtain ⟨_, facts⟩ := mi.procs
  unfold Engine.schedule
  simp only [Id.run]
  cases ht : s.external.taskAt? pid1 with
  | none => trivial
  | some ref =>
    dsimp only
    have found : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
    have settled := mi.pid1.settled _ found
    obtain ⟨p, row, alive, _, _⟩ := mi.pid1.pid1Process.group
    have group : ref.task.process = .namespaceInit := facts.leaders _ _ found
    have dead : (s.external.process? ref.task.process).bind (·.groupExit) = none := by
      rw [group, row]
      exact alive
    have idle : ref.task.exitWork = none := settled.idle
    have calm : ref.task.signalPending = false := mi.pid1.pid1Quiet.not_pending found
    by_cases current : (s.external.current == some pid1) = true
    · rw [ite_eq_left current]
      cases ref.task.phase <;> first | exact ⟨rfl, .refl _⟩ | trivial
    rw [ite_eq_right current]
    by_cases busy : (ref.task.phase == .exec && ((s.external.process? ref.task.process).bind (·.groupExit)).isNone &&
      !s.external.onlyThread pid1 ref.task.process) = true
    · rw [ite_eq_left busy]; trivial
    · rw [ite_eq_right busy]
      let finish (k : KernelData) (incoming : Option Machine.ThreadContext)
          (interrupted : Option (BitVec 64 × Syscalls.Errno)) : Step.Result := Id.run do
        let k := {k with current := some pid1}
        if ref.task.exitWork.isSome then return .next {s with external := k} []
        if let some status := (s.external.process? ref.task.process).bind (·.groupExit) then
          match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) {s with external := k} ref.task.process status with
          | .next next events =>
            if (next.external.task? pid1).any (·.exitWork.isSome) then
              return .next {next with external.current := some pid1} events
            return .next next events
          | result => return result
        match incoming with
        | none => return .next {s with external := k} []
        | some context => return Engine.deliverSignals P {context.installUser s with
            external := k.setTask pid1 {ref.task with phase := .user}} pid1 [] interrupted
      have tail (k : KernelData) (kept : ExitsKept s.external k) (i : Option Machine.ThreadContext) :
          switchPost s.external (finish k i none) := by
        have selected := kept.current (some pid1)
        unfold finish
        simp only [Id.run]
        split
        · exact ⟨rfl, selected⟩
        · split
          · rename_i status grp
            rw [dead] at grp
            cases grp
          · cases i with
            | none => exact ⟨rfl, selected⟩
            | some c =>
              let new : Task := {ref.task with phase := .user}
              have row : (({k with current := some pid1} : KernelData).setTask pid1 new).task? pid1 = some new := by
                rw [task?_setTask]
                simp
              dsimp only
              rw [VM.deliverSignals_quiet
                (by rw [row]; change (!ref.task.signalPending) = true; rw [calm]; rfl)
                (by rw [row]; change (!ref.task.rseqNotify) = true; rw [settled.notify]; rfl) [] none]
              refine ⟨rfl, selected.set pid1 new ?_⟩
              rw [found]
              exact idle.symm
      let outgoing (i : Option Machine.ThreadContext) (j : Option (BitVec 64 × Syscalls.Errno)) :
          Step.Result := Id.run do
        let mut kernel := s.external
        if let some current := kernel.current then
          let some task := kernel.task? current | return .reject
          match task.phase with
          | .user =>
            let outgoing := Machine.ThreadContext.capture s
            if outgoing.inShadow then return .reject
            if Machine.debugPending s then return .gap (.feature "a pending debug trap")
            if s.CPL != 3 then return .reject
            kernel := kernel.setTask current { Rseq.scheduleRefresh task with phase := .parked outgoing }
          | .starting _ _ | .exiting _ | .exec => pure ()
          | .parked _ | .syscall _ | .trapped _ | .blocked _ _ | .interrupted _ _ => return .reject
        return finish kernel i j
      have out (i : Option Machine.ThreadContext) : switchPost s.external (outgoing i none) := by
        have parked {tid task} (row : s.external.task? tid = some task) (user : task.phase = .user) :
            ExitsKept s.external (s.external.setTask tid
              {Rseq.scheduleRefresh task with phase := .parked (Machine.ThreadContext.capture s)}) := by
          refine (ExitsKept.refl _).set tid _ ?_
          rw [row]
          simp [Task.exitWork, user]
        unfold outgoing
        simp only [Id.run]
        repeat' first
          | exact tail _ (.refl _) _
          | exact tail _ (parked (by assumption) (by assumption)) _
          | trivial
          | split
      have good := settled.phase
      cases ph : ref.task.phase with
      | parked c => exact out (some c)
      | interrupted _ _ | starting _ _ | exiting _ | exec =>
        rw [ph] at good
        exact good.elim
      | blocked e w =>
        have ext : ¬ ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true := by
          rw [dead]
          simp
        simp only [ext]
        trivial
      | user | syscall _ | trapped _ => trivial

/-- A scheduling decision for PID 1 emits no event and keeps the process table and every task's
exit work. -/
theorem switch_in_exits {s u : KernelState} {es} (mi : MachineInv s)
    (step : Engine.step P s (.schedule pid1) = .next u es) :
    es = [] ∧ ExitsKept s.external u.external := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  have post := switch_post mi
  rwa [step] at post

/-- An instruction of PID 1 emits no event and keeps the process table and every task's exit
work. -/
theorem run_pid1_exits {h s w u es i} (inv : Invariant installed h s w) (mi : MachineInv s)
    (cur : s.external.current = some pid1) (step : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ ExitsKept s.external u.external := by
  have generated : GeneratedSignalFrame := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame.signalFrame
  have attempt {x : KernelState} (task : KernelData.UserExecution s.external pid1)
      (found : Attempt.run P s task i = .completed x ∨ Attempt.run P s task i = .syscall x ∨
        ∃ trap, Attempt.run P s task i = .trap trap x) : ExitsKept s.external x.external := by
    have groups : s.external.processes = x.external.processes :=
      congrArg Prod.fst (attempt_processFrame generated.processFrame i task found)
    refine ⟨groups.symm, ?_⟩
    intro q
    have views := attempt_signalFrame generated q i task found
    have same := congrArg (fun v => v.bind (fun row => row.2.1)) views
    cases hs : s.external.task? q <;> cases hu : x.external.task? q <;>
      simpa only [hs, hu, Option.map_some, Option.map_none, Option.bind_some, Option.bind_none,
        taskSignalView] using same.symm
  simp only [Engine.step, cur, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ite_false] at step
  cases active : s.external.userExecution? pid1 with
  | none => simp [active] at step
  | some task =>
    simp only [active] at step
    cases ran : Attempt.run P s task i with
    | reject | gap => simp [ran] at step
    | completed x =>
      simp only [ran] at step
      cases step
      exact ⟨rfl, attempt task (.inl ran)⟩
    | syscall x =>
      simp only [ran] at step
      cases caller : x.external.userExecution? pid1 with
      | none => simp [caller] at step
      | some ref =>
        simp only [caller] at step
        cases step
        refine ⟨rfl, (attempt task (.inr (.inl ran))).set pid1 _ ?_⟩
        have found : s.external.task? pid1 = some task.task := Option.eq_some_of_isSome task.present
        have user : task.task.phase.isUser = true := task.user
        cases phase : task.task.phase <;> simp [phase, Task.Phase.isUser] at user
        simp [found, Task.exitWork, phase]
    | trap trap x => exact (Fields.Pid1.pid1NoTrap inv mi task trap x ran).elim

end ProvableZdr.Gate.Proof.QuietRest
