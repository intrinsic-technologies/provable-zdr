import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillGroupKernel
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskIODispatch
import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillResume
import ProvableZdr.Gate.Proof.Machine.ProcessWrite
import ProvableZdr.Gate.Proof.Machine.Fields.Procs

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.ExitCommit
open Spec Spec.Gate LinuxUser LinuxUserProofs Procs Walk KfSigkill
open Sub.KfFields

/-- An intermediate wait can reap a group. An exiting row agrees with its group
whenever that group is present. Task validity supplies its presence at the endpoint. -/
private def PresentRows (k : KernelData) : Prop :=
  (∀ ⦃tid : Tid⦄ ⦃work : Task.ExitWork⦄ ⦃p : Process⦄, tid ≠ pid1 →
    (k.task? tid).bind Task.exitWork = some work → k.process? tid.toProcessId = some p →
    p.groupExit = some work.status) ∧ TaskLeaders k

private theorem ofCommitments {k} (old : ChildExitCommitments k) (leaders : TaskLeaders k) :
    PresentRows k := by
  refine ⟨?_,leaders⟩
  intro tid w p off work group
  simpa only [groupExitOf,group,Option.bind_some] using old off work

private theorem commitments {k : KernelData} {child sel} (p : PresentRows k)
    (facts : Facts {k with current := sel} child) : ChildExitCommitments k := by
  intro tid work off hit
  obtain ⟨t,row,_⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨g,group⟩ := row_process facts.tasks (show ({k with current := sel} : KernelData).task? tid = some t from row)
  change k.process? t.process = some g at group
  rw [p.2 tid t row] at group
  simpa only [groupExitOf,group,Option.bind_some] using p.1 off hit group

private theorem presentTables {k u : KernelData} (h : PresentRows k)
    (tasks : u.tasks = k.tasks) (groups : u.processes = k.processes) : PresentRows u := by
  refine ⟨?_,h.2.of_tables tasks⟩
  simpa only [KernelData.task?,KernelData.process?,tasks,groups] using h.1

private theorem presentStage {k : KernelData} {pid proc} (h : PresentRows k)
    (found : k.process? pid = some proc) (status : ExitStatus) :
    PresentRows (VM.startGroupExitMembers k pid proc status (k.threadsInOrder pid)) := by
  refine ⟨?_,leaders_of_kept (ScheduleRows.group_exit _ _ _ _ _) h.2⟩
  intro tid work g off hit group
  by_cases target : pid = tid.toProcessId
  · subst pid
    have code := startGroupExit_commits k found status (k.threadsInOrder tid.toProcessId)
    rw [group,Option.bind_some] at code
    rw [code]
    rcases startGroupExit_work_origin k tid.toProcessId proc status _ tid hit with was | fresh
    · rw [h.1 off was found]; rfl
    · exact congrArg some fresh.symm
  · have kept := staged_row_any h.2 target proc status
    rw [kept.group] at group
    rw [kept.task] at hit
    exact h.1 off hit group

private theorem presentReap {k : KernelData} (h : PresentRows k) (pid parent : ProcessId)
    (total : ResourceUsage) : PresentRows ((k.reapProcess pid).modifyProcess parent
      fun p => {p with reapedUsage := p.reapedUsage.add total}) := by
  have leaders : TaskLeaders (k.reapProcess pid) := by
    intro q z hz
    have v := reap_task_signalView k pid q
    rw [hz] at v
    obtain ⟨x,was,view⟩ := Option.map_eq_some_iff.mp v.symm
    exact (congrArg Prod.fst view).symm.trans (h.2 q x was)
  refine ⟨?_,leaders⟩
  intro tid work p off hit group
  change ((k.reapProcess pid).task? tid).bind Task.exitWork = some work at hit
  have views := congrArg (fun obs => obs.bind (fun v => v.2.1)) (reap_task_signalView k pid tid)
  have was : (k.task? tid).bind Task.exitWork = some work := by
    simp only [Option.bind_map,Function.comp_def,taskSignalView] at views
    exact views.symm.trans hit
  have retained {q : Process} (row : (k.reapProcess pid).process? tid.toProcessId = some q) :
      q.groupExit = some work.status := by
    by_cases same : tid.toProcessId = pid
    · rw [same] at row
      simp [KernelData.reapProcess,KernelData.process?] at row
    · rw [reap_process same] at row
      exact h.1 off was row
  rcases process?_modifyProcess _ _ _ _ group with same | ⟨q,row,rfl⟩
  · exact retained same
  · exact retained (q := q) row

private instance : RetryWalk.BodyEdits PresentRows where
  tables h tasks _ _ _ _ groups _ _ := presentTables h tasks groups
  task {k i t a} h row _ _ process _ _ live := by
    refine ⟨?_,leaders_setTask h.2 row process⟩
    intro tid work p child hit group
    rw [task?_setTask] at hit
    split at hit
    · simp [live] at hit
    · exact h.1 child hit group
  stores h edits := by cases MemoryFrame.of_stores edits; exact presentTables h rfl rfl
  queue {k} id info h := by
    refine ⟨?_,leaders_modifyTask _ h.2 (fun _ => rfl)⟩
    intro tid work p child hit group
    apply h.1 child _ group
    rw [Procs.task?_modifyTask] at hit
    split at hit
    · subst tid
      rw [← hit]
      cases row : k.task? id <;> rfl
    · exact hit
  fatal _ _ status h found := presentStage h found status
  reap pid parent total h := presentReap h pid parent total
  grow _ h := by unfold StackGrowth.grow; split <;> exact presentTables h rfl rfl

private instance : TaskIO.Edits PresentRows where
  tables h tasks _ _ _ groups := presentTables h tasks groups
  sync file h := presentTables h (Handlers.syncFile _ file).tasks (Handlers.syncFile _ file).processes

theorem io {s : KernelState} {tid answers r} (mi : MachineInv s) (old : ChildExitCommitments s.external)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ChildExitCommitments r.kernel := by
  obtain ⟨child,facts⟩ := mi.procs
  have raw := TaskIO.dispatch mi (ofCommitments old facts.leaders) call member ran
  have state : TransferCall.State s.external tid child r.kernel := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h|h|h|h
    · exact TransferCall.readState mi facts call ((BitVec.eq_of_toNat_eq (y := 0#64) h) ▸ ran)
    · exact TransferCall.writeState mi facts call ((BitVec.eq_of_toNat_eq (y := 1#64) h) ▸ ran)
    · exact TransferCall.readvState mi facts call ((BitVec.eq_of_toNat_eq (y := 19#64) h) ▸ ran)
    · exact TransferCall.writevState mi facts call ((BitVec.eq_of_toNat_eq (y := 20#64) h) ▸ ran)
  exact commitments raw state.handler.facts

private instance : RetryWalk.ReleaseTables PresentRows where
  tables h tasks _ _ _ _ groups := presentTables h tasks groups

theorem resume {h s u w es owner answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : ChildExitCommitments s.external)
    (step : Engine.step P s (.resume owner answers) = .next u es) : ChildExitCommitments u.external := by
  obtain ⟨_,before⟩ := mi.procs
  obtain ⟨_,after⟩ := Fields.Procs.step_resume inv mi step
  have kept := TaskRetry.preserve mi (ofCommitments old before.leaders) step
  exact commitments (sel := u.external.current) kept after

end ProvableZdr.Gate.Proof.Extra.EngineReplay.ExitCommit
