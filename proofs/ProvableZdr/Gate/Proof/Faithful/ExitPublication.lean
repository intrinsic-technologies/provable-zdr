import ProvableZdr.Gate.Proof.Machine.ScheduleRows
import ProvableZdr.Gate.Proof.Files.CreateSchedule

namespace ProvableZdr.Gate.Proof.Frame
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A run can enter exit work after a trap. A task still in the table has
no published exit status, and staging its exit preserves every older status. -/
theorem run_no_publication {s u : KernelState} {inputs es} (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    ∀ pid st, (u.external.process? pid).bind Process.exitStatus = some st →
      (s.external.process? pid).bind Process.exitStatus = some st := by
  let platform := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
  rcases Files.run_relation_or_trapped (fun k v => v.processes = k.processes)
      (fun i t ran => (Files.attempt_processes platform i t ran).2.1)
      (fun _ _ same => same) step with
    same | ⟨tid, task, mid, trap, ref, _, _, ran, _, same, edge⟩
  · intro pid st pub
    simpa only [KernelData.process?, same] using pub
  · obtain ⟨proc, sig, present, _, rfl⟩ := accepted_trap_groupExit mi task ran ref edge
    have taskAt : s.external.task? tid = some task.task := Option.get_mem task.present
    have midAt : mid.external.task? tid = some ref.task := Option.get_mem ref.present
    have group := (Files.attempt_processes platform inputs task (.inr (.inr ⟨trap, ran⟩))).2.2 tid
    rw [midAt,taskAt] at group
    have src : s.external.process? task.task.process = some proc := by
      simpa only [KernelData.process?, same, Option.some.inj group] using present
    obtain ⟨_, facts⟩ := mi.procs
    have member := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr taskAt
    have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp facts.tasks).2 (tid,task.task) member
    simp only [Bool.and_eq_true] at row
    have live := row.1.1.1.1.1.2
    change (s.external.process? task.task.process).any (·.exitStatus.isNone) = true at live
    rw [src] at live
    have leader : proc.leaderExitStatus = none := Option.isNone_iff_eq_none.mp
      ((Procs.exit_isNone proc).symm.trans live)
    intro pid st status
    have old := staged_keeps_published _ _ _ _ present leader pid st status
    simpa only [KernelData.process?,same] using old

/-- A zombie occupies the only child process slot. Its leader has gone and
the init process has no published status. -/
theorem only_init_of_publication {s : KernelState} (mi : MachineInv s) {pid p st}
    (found : s.external.process? pid = some p) (published : p.exitStatus = some st) :
    VM.OnlyTask s pid1 := by
  obtain ⟨child,facts⟩ := mi.procs
  rcases facts.domain.group pid (Std.TreeMap.mem_iff_isSome_getElem?.mpr
      (Option.isSome_of_eq_some found)) with init | group
  · obtain ⟨parent,lookup,_,leader,_⟩ := mi.pid1.pid1Process.group
    subst pid
    cases Option.some.inj (lookup.symm.trans found)
    simp [Process.exitStatus,leader] at published
  · intro tid task taskAt
    rcases facts.domain.task tid (Std.TreeMap.mem_iff_isSome_getElem?.mpr
        (Option.isSome_of_eq_some taskAt)) with init | tracked
    · exact init
    · subst child
      have id := Option.some.inj group
      have parent := facts.leaders tid task taskAt
      have member := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr taskAt
      have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp facts.tasks).2 (tid,task) member
      simp only [Bool.and_eq_true] at row
      have live := row.1.1.1.1.1.2
      change (s.external.process? task.process).any (·.exitStatus.isNone) = true at live
      simp [parent,← id,found,published] at live

/-- With only init in the task table a switch preserves the process table,
including a child waiting for its status to be reaped. -/
private theorem single_schedule_processes {s u : KernelState} {tid es} (mi : MachineInv s)
    (single : VM.OnlyTask s pid1) (step : Engine.step P s (.schedule tid) = .next u es) :
    u.external.processes = s.external.processes := by
  apply Files.single_schedule_cases (fun _ v _ => v.external.processes = s.external.processes)
    single mi.pid1.pid1Process rfl rfl _ step
  intro ref ctx intr
  let k := ({s.external with current := some pid1} : KernelData).setTask pid1 {ref.task with phase := .user}
  let v := {ctx.installUser s with external := k}
  have task : v.external.task? pid1 = some {ref.task with phase := .user} := by
    change (KernelData.setTask _ pid1 _).task? pid1 = _
    simp only [task?_setTask,ite_true]
  have quiet : ({ref.task with phase := .user} : Task).signalPending = false :=
    mi.pid1.pid1Quiet.not_pending (t := ref.task) (Option.get_mem ref.present)
  change Files.OnNext _ (Engine.deliverSignals P v pid1 [] intr)
  cases run : Engine.deliverSignals P v pid1 [] intr with
  | next next es =>
    change next.external.processes = s.external.processes
    simp only [Engine.deliverSignals, task, quiet, Bool.false_eq_true, ite_false] at run
    obtain ⟨mid, before, after⟩ := onUserReturn_processView run
    cases intr <;> cases before <;> exact congrArg Prod.fst after
  | _ => trivial

theorem schedule_no_publication {s u : KernelState} {tid es} (mi : MachineInv s)
    (target : MachineInv u) (step : Engine.step P s (.schedule tid) = .next u es) :
    NewExitPublication ⟨s,.schedule tid,u,es⟩ := by
  intro id p st found published fresh
  have after := only_init_of_publication target found published
  have rows := ScheduleRows.schedule (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) step
  have before : VM.OnlyTask s pid1 := by
    intro t task present
    have kept := rows.tasks t
    rw [present] at kept
    obtain ⟨next,atNext,_⟩ := Option.map_eq_some_iff.mp kept
    exact after t next atNext
  have same := single_schedule_processes mi before step
  exact (fresh (by simpa only [KernelData.process?, same] using
    (Option.bind_eq_some_iff.mpr ⟨p,found,published⟩ :
      (u.external.process? id.toProcessId).bind Process.exitStatus = some st))).elim

end ProvableZdr.Gate.Proof.Frame
