import ProvableZdr.Gate.Proof.Machine.Extra.WaitScan
import ProvableZdr.Gate.Proof.Machine.Extra.PauseStep
import ProvableZdr.Gate.Contracts.Launch.ForkInterruptResume

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

private theorem of_scan {h s u task entry wait next answers es} (stop : KernelStop h s) (noStart : NoStarting s.external)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry wait)
    (phase : next = task.phase ∨ ∃ value, next = .parked (entry.complete value))
    (scan : (resume pid1).run ⟨s.external,answers,[],none,Engine.cpuInfo P⟩ =
      .ok (0,⟨scanKernel s.external task entry next,answers,[],none,Engine.cpuInfo P⟩))
    (accepted : Engine.step P s (.resume pid1 answers) = .next u es) :
    KernelStop (h ++ [⟨s,.resume pid1 answers,u,es⟩]) u := by
  obtain ⟨r,raw,rfl⟩ := Resume.resume_cases accepted
  simp only [Syscalls.run,runOutcome,StateT.run_map,scan] at raw
  dsimp only [bind,Except.bind,Functor.map,Except.map] at raw
  cases answers <;> cases raw
  exact recorded_step stop noStart found blocked s.external.time next (phase.imp_right Or.inr)

/-- An accepted wait4 that did not reap a child only parks the caller with
ECHILD or leaves the exact same wait blocked on the live child. -/
theorem wait_scan_step {h s u task entry target addr usage answers es} (stop : KernelStop h s) (mi : MachineInv s)
    (noStart : NoStarting s.external) (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.child target addr usage))
    (accepted : Engine.step P s (.resume pid1 answers) = .next u es)
    (reaped : ∀ child p status, target = .pid child → s.external.process? child.toProcessId = some p →
      p.parentThread = some pid1 → p.exitStatus = some status → KernelStop (h ++ [⟨s,.resume pid1 answers,u,es⟩]) u) :
    KernelStop (h ++ [⟨s,.resume pid1 answers,u,es⟩]) u := by
  obtain ⟨_,facts⟩ := mi.procs
  have off := Procs.blocked_off_current facts.tasks found blocked
  have quiet := mi.pid1.pid1Quiet.not_pending found
  have normal : answers.head? ≠ some .interrupt := by
    intro head
    obtain ⟨rest,rfl⟩ := List.head?_eq_some_iff.mp head
    have no := quiet_interruptible_resume_reject rest found blocked off quiet (by rfl)
    rw [no] at accepted
    contradiction
  have args := (stop.blocked _ _ _ _ found blocked (.inl rfl)).1
  obtain ⟨_,_,_,_,rfl,_,child,_,_,_,rfl | rfl⟩ := args
  · cases group : s.external.process? child.toProcessId with
    | none =>
      apply of_scan stop noStart found blocked (.inr ⟨Errno.ECHILD.result,rfl⟩) _ accepted
      apply empty_scan_run found blocked off normal mi.pid1.noKvm
      simp [show (({s.external with current := some pid1}).setTask pid1
        {task with phase := .syscall entry}).process? child.toProcessId = none from group]
    | some proc =>
      by_cases self : child.toProcessId = .namespaceInit
      · have absent := facts.initParent proc (self ▸ group)
        apply of_scan stop noStart found blocked (.inr ⟨Errno.ECHILD.result,rfl⟩) _ accepted
        apply empty_scan_run found blocked off normal mi.pid1.noKvm
        simp [show (({s.external with current := some pid1}).setTask pid1
          {task with phase := .syscall entry}).process? child.toProcessId = some proc from group,
          KernelData.parentProcess?,absent]
      · have parent := facts.parents _ _ group self
        cases status : proc.exitStatus with
        | none =>
          exact of_scan stop noStart found blocked (.inl rfl)
            (live_scan_run found blocked off quiet group parent status normal) accepted
        | some code => exact reaped child proc code rfl group parent status
  · exact of_scan stop noStart found blocked (.inr ⟨Errno.ECHILD.result,rfl⟩)
      (empty_scan_run found blocked off normal mi.pid1.noKvm (by rfl)) accepted

end ProvableZdr.Gate.Proof.Extra.KernelStop
