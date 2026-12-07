import ProvableZdr.Gate.Proof.Files.DefaultRun
import ProvableZdr.Gate.Proof.Files.Schedule
import ProvableZdr.Gate.Proof.Machine.ChildKept

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Files

/-- `EngineSocketFree` needs of the tasks only their address space and descriptor table, and of the
tables and open descriptions only that none is added and each target is kept. -/
theorem engine_socket_free_of_tasks {s u : KernelState} (old : EngineSocketFree s)
    (exe : ∀ id, (u.external.space? id).bind (·.executable) =
      (s.external.space? id).bind (·.executable))
    (tables : TablesKept s.external u.external)
    (files : FilesKept s.external u.external)
    (tasks : ∀ tid new, u.external.task? tid = some new →
      ∃ prev, s.external.task? tid = some prev ∧ new.space = prev.space ∧
        new.fileTable = prev.fileTable) : EngineSocketFree u := by
  intro tid task space found mapped executable fd file held id sock
  obtain ⟨prev, was, sameSpace, sameTable⟩ := tasks tid task found
  have ex := exe task.space
  rw [mapped, Option.bind_some, executable, sameSpace] at ex
  cases oldSpace : s.external.space? prev.space with
  | none => rw [oldSpace] at ex; contradiction
  | some before =>
    rw [oldSpace, Option.bind_some] at ex
    simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at held
    obtain ⟨task', found', table, tabled, entry, slot, opened⟩ := held
    cases Option.some.inj (found.symm.trans found')
    obtain ⟨table0, tabled0, keep⟩ := tables _ table tabled
    obtain ⟨file0, opened0, _, target⟩ := files.opened _ file opened
    have target0 : file0.target = .socket id := by
      rcases target with same | ⟨a, b, after, _⟩ | ⟨a, b, after, _⟩ | ⟨a, b, after, _⟩
      · rw [← same]; exact sock
      all_goals rw [sock] at after; cases after
    refine old tid prev before was oldSpace ex.symm fd file0 ?_ id target0
    simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff]
    exact ⟨prev, was, table0, by simpa only [sameTable] using tabled0, entry, keep fd entry slot, opened0⟩

theorem engine_socket_free_of_frame {s u : KernelState}
    (old : EngineSocketFree s) (frame : ChildKept s.external u.external) :
    EngineSocketFree u :=
  engine_socket_free_of_tasks old frame.exe frame.tables frame.files (fun tid new found =>
    let ⟨prev, was, keeps⟩ := frame.tasks tid new found
    ⟨prev, was, keeps.1, keeps.2.1⟩)

/-- A generated PID-1 instruction run preserves `EngineSocketFree`: the arrival at `SYSCALL`
changes a phase only. -/
theorem engine_socket_free_of_run (platform : GeneratedPlatformFrame) {s u : KernelState} {i es}
    (old : EngineSocketFree s) (process : Pid1ProcessFacts s.external)
    (actions : defaultActions s.external)
    (step : Engine.step P s (.run i) = .next u es) : EngineSocketFree u := by
  rcases ChildKept.run platform process actions step with frame | ⟨tid, mid, caller, entry, _, frame, found, eq⟩
  · exact engine_socket_free_of_frame old frame
  · refine engine_socket_free_of_tasks old ?_ ?_ ?_ ?_
    · rw [eq]; exact frame.exe
    · rw [eq]; exact frame.tables
    · rw [eq]; exact frame.files
    · intro other new present
      rw [eq, LinuxUserProofs.task?_setTask] at present
      split at present
      · rename_i same; subst same
        cases present
        obtain ⟨prev, was, keeps⟩ := frame.tasks tid caller found
        exact ⟨prev, was, keeps.1, keeps.2.1⟩
      · obtain ⟨prev, was, keeps⟩ := frame.tasks other new present
        exact ⟨prev, was, keeps.1, keeps.2.1⟩

/-- Saving or restoring a task context and delivering default signals preserves
`EngineSocketFree`. -/
theorem engine_socket_free_of_schedule {s u : KernelState} {tid es}
    (ready : DeliveryReady s.external) (old : EngineSocketFree s)
    (step : Engine.step P s (.schedule tid) = .next u es) : EngineSocketFree u :=
  engine_socket_free_of_frame old (ChildKept.schedule ready step)

private theorem protocols_of_copy {k u : KernelData}
    (old : OnlyVsockSockets k) (frame : CopyFrame k u) : OnlyVsockSockets u := by
  intro id sock found
  exact old id sock (by simpa only [KernelData.socket?, frame.sockets] using found)

/-- A generated PID-1 instruction run preserves the socket protocol field.
The signal-disposition and PID-1 process facts are the machine-invariant inputs.
-/
theorem run_protocols_of_frame {s u : KernelState} {i es}
    (platform : GeneratedPlatformFrame) (process : Pid1ProcessFacts s.external)
    (actions : defaultActions s.external) (old : OnlyVsockSockets s.external)
    (step : Engine.step P s (.run i) = .next u es) : OnlyVsockSockets u.external := by
  exact protocols_of_copy old (run_default_frame platform process actions step)

/-- Saving or restoring a task context and delivering default signals preserves
the socket protocol field.
-/
theorem schedule_protocols_of_ready {s u : KernelState} {tid es}
    (ready : DeliveryReady s.external) (old : OnlyVsockSockets s.external)
    (step : Engine.step P s (.schedule tid) = .next u es) : OnlyVsockSockets u.external := by
  exact protocols_of_copy old (schedule_default_frame ready step)

end ProvableZdr.Gate.Proof
