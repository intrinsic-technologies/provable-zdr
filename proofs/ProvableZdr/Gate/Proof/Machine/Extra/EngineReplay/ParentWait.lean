import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentResume
import ProvableZdr.Gate.Proof.Machine.Extra.WaitScanStep

/-!
# PID 1's wait4 retry while a child task runs

With a child task present, every process other than namespace init is that task's group, and its
exit status is unpublished (`Procs.Facts`). A retry of PID 1's wait4 therefore never reaps: it
returns ECHILD (`empty_scan_run`) or restores the same blocked row (`live_scan_run`). Either result
only replaces PID 1's row, keeps the clock and emits nothing, and its call keeps the outstanding
child, so the engine replay survives (`pid1EditStep`).
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- Copy of the private `Resume.next_of_ite`. -/
private theorem next_of_ite' {c : Prop} [Decidable c] {x : Step.Result} {u : KernelState}
    {es : List Event} (h : (if c then Step.Result.reject else x) = .next u es) : x = .next u es := by
  split at h
  · contradiction
  · exact h

/-- Copy of `Resume.resume_cases`, keeping the events. -/
theorem resume_cases_events {s u : KernelState} {tid : Tid} {answers es}
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    ∃ result, Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) =
      .ok result ∧ u = {s with external := result.kernel} ∧ es = result.events := by
  simp only [Engine.step] at step
  split at step
  · contradiction
  have step := next_of_ite' step
  have step := next_of_ite' step
  cases ran : Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) with
  | error stop =>
    rw [ran] at step
    cases stop <;> contradiction
  | ok result =>
    rw [ran] at step
    simp only [Rseq.guardTransition] at step
    split at step
    · cases step
      exact ⟨result, rfl, rfl, rfl⟩
    · contradiction

/-- A wait4 retry that only rescans replaces PID 1's row and nothing else. -/
theorem scan_shape {s u : KernelState} {answers es} {task : Task} {entry : SyscallEntry} {next : Task.Phase}
    (found : s.external.task? pid1 = some task)
    (scan : (Syscalls.resume pid1).run ⟨s.external,answers,[],none,Engine.cpuInfo P⟩ =
      .ok (0,⟨KernelStop.scanKernel s.external task entry next,answers,[],none,Engine.cpuInfo P⟩))
    (step : Engine.step P s (.resume pid1 answers) = .next u es) :
    u = {s with external := {s.external with
      tasks := s.external.tasks.insert pid1 {task with phase := next}, time := s.external.time}} ∧ es = [] := by
  obtain ⟨r,raw,hu,he⟩ := resume_cases_events step
  simp only [Syscalls.run,runOutcome,StateT.run_map,scan] at raw
  dsimp only [bind,Except.bind,Functor.map,Except.map] at raw
  cases answers <;> cases raw
  subst hu he
  refine ⟨?_,rfl⟩
  show ({s with external := KernelStop.scanKernel s.external task entry next} : KernelState) = _
  unfold KernelStop.scanKernel
  dsimp only
  rw [setTask_setTask_of_present (k := {s.external with current := some pid1}) found]
  rfl

/-- A PID-1 wait4 call that re-blocks or fails keeps the outstanding child. -/
theorem childAfter_wait_keep {child : Option Tid} {e : Edge} {c : Call} (hc : e.call = some c)
    (nr : c.nr = 61) (res : c.result = none ∨ ∃ n, c.result = some n ∧ n < 0) :
    childAfter child e = child := by
  unfold childAfter
  rw [hc]
  dsimp only
  rcases res with r | ⟨n,r,neg⟩
  · simp [nr,r]
  · cases child with
    | none => simp [nr,r]
    | some tid =>
      simp [nr,r]
      intro eq
      omega

/-- With a second task still present, a PID-1 wait4 retry can only rescan or return ECHILD. -/
theorem pid1WaitScan {h s answers u es task entry tg a us tid t}
    (src : SourceFacts h s) (ne : tid ≠ pid1)
    (row : s.external.task? tid = some t) (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.child tg a us))
    (step : Engine.step P s (.resume pid1 answers) = .next u es) :
    ∃ next : Task.Phase, (next = task.phase ∨ next = .parked (entry.complete Errno.ECHILD.result)) ∧
      (Syscalls.resume pid1).run ⟨s.external,answers,[],none,Engine.cpuInfo P⟩ =
        .ok (0,⟨KernelStop.scanKernel s.external task entry next,answers,[],none,Engine.cpuInfo P⟩) := by
  have mi := src.machine
  have stop := src.extra.stop
  obtain ⟨_,facts⟩ := mi.procs
  have off := Procs.blocked_off_current facts.tasks found blocked
  have quiet := mi.pid1.pid1Quiet.not_pending found
  have normal : answers.head? ≠ some .interrupt := by
    intro head
    obtain ⟨rest,rfl⟩ := List.head?_eq_some_iff.mp head
    have no := quiet_interruptible_resume_reject rest found blocked off quiet (by rfl)
    rw [no] at step
    contradiction
  have args := (stop.blocked _ _ _ _ found blocked (.inl rfl)).1
  obtain ⟨_,_,_,_,rfl,_,child,_,_,_,rfl | rfl⟩ := args
  · cases group : s.external.process? child.toProcessId with
    | none =>
      refine ⟨_,.inr rfl,?_⟩
      apply KernelStop.empty_scan_run found blocked off normal mi.pid1.noKvm
      simp [show (({s.external with current := some pid1}).setTask pid1
        {task with phase := .syscall entry}).process? child.toProcessId = none from group]
    | some proc =>
      by_cases self : child.toProcessId = .namespaceInit
      · have absent := facts.initParent proc (self ▸ group)
        refine ⟨_,.inr rfl,?_⟩
        apply KernelStop.empty_scan_run found blocked off normal mi.pid1.noKvm
        simp [show (({s.external with current := some pid1}).setTask pid1
          {task with phase := .syscall entry}).process? child.toProcessId = some proc from group,
          KernelData.parentProcess?,absent]
      · have parent := facts.parents _ _ group self
        cases status : proc.exitStatus with
        | none =>
          exact ⟨_,.inl rfl,KernelStop.live_scan_run found blocked off quiet group parent status normal⟩
        | some code =>
          exfalso
          have memT : tid ∈ s.external.tasks :=
            Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row)
          have memP : child.toProcessId ∈ s.external.processes :=
            Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some group)
          have engine := (facts.domain.task tid memT).resolve_left ne
          have same := (facts.domain.group _ memP).resolve_left self
          rw [← engine] at same
          have pidEq : child.toProcessId = tid.toProcessId := by simpa using same
          have leader := facts.leaders tid t row
          have valid := facts.tasks
          simp only [KernelData.tasksValid, Bool.and_eq_true] at valid
          have here := List.all_eq_true.mp valid.2 (tid, t) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row)
          simp only [Bool.and_eq_true] at here
          have live : (s.external.process? t.process).any (·.exitStatus.isNone) = true := here.1.1.1.1.1.2
          rw [leader, ← pidEq, group] at live
          simp [status] at live
  · exact ⟨_,.inr rfl,KernelStop.empty_scan_run found blocked off normal mi.pid1.noKvm (by rfl)⟩

/-- PID 1's wait4 retry with a child task present retains the engine replay. -/
theorem pid1Wait4Resume : Pid1Wait4Resume := by
  intro h s w answers u es task entry tg a us inv src present found blocked step
  obtain ⟨tid,t,ne,row⟩ := present
  have number : Engine.syscallNumber entry.context = 61 := (src.extra.stop.pid1WaitArgs found blocked).1
  obtain ⟨next,which,scan⟩ := pid1WaitScan src ne row found blocked step
  obtain ⟨shape,empty⟩ := scan_shape found scan step
  obtain ⟨c,hc⟩ := pid1Call_some (u := u) (answers := answers) (es := es) found blocked
  obtain ⟨who,nr⟩ := pid1Call found blocked hc
  have nr61 : c.nr = 61 := by rw [nr,number]; rfl
  refine pid1EditStep inv src found blocked step shape empty rfl rfl ?_ (by rw [number]; decide) ?_
  · rcases which with rfl | rfl <;> simp [Task.exitWork,blocked]
  · rw [outstandingChild_snoc]
    apply childAfter_wait_keep hc nr61
    obtain ⟨_,_,_,_,_,_,_,_,res⟩ := Contracts.Attempt.call_resume (e := ⟨s,.resume pid1 answers,u,es⟩) rfl hc
    rw [res]
    have atU : u.external.task? pid1 = some {task with phase := next} := by
      rw [shape]
      simp [task?_edit]
    rcases which with rfl | rfl
    · left
      simp [Contracts.Attempt.callValue,atU,blocked]
    · right
      refine ⟨(Errno.ECHILD.result).toInt,?_,by decide⟩
      simp [Contracts.Attempt.callValue,atU,Contracts.Attempt.complete_rax]

/-- Every resume, from the image frame, `Pid1ChildWaits` and `Pid1BlockedNumber`. -/
theorem advanceResumeStopsFromSource (frame : SourceImageFrame) (waits : Pid1ChildWaits) (numbers : Pid1BlockedNumber) :
    AdvanceResume :=
  advanceResumeWiredFromSource frame waits numbers pid1Wait4Resume

end ProvableZdr.Gate.Proof.Extra.EngineReplay
