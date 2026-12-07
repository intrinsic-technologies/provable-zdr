import ProvableZdr.Gate.Proof.Machine.Extra.ChildWalk
import ProvableZdr.Gate.Proof.Machine.Extra.ChildNetwork
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Schedule
import ProvableZdr.Gate.Contracts.CallSetup.FrameSwitch

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- A switch that restores the same saved user view preserves every setup
row. The scheduler's resource frame supplies the actual space, descriptor
table, open file descriptions and bytes at both ends of the switch. -/
theorem childSetup_schedule_of_saved {s u : KernelState} {next es} (mi : MachineInv s)
    (old : ChildSetup s) (step : Engine.step P s (.schedule next) = .next u es)
    (context : ∀ tid r, tid ≠ pid1 → taskResume? u tid = some r → taskResume? s tid = some r) : ChildSetup u := by
  intro tid r other gate saved
  have frame := KernelFrame.schedule mi step
  obtain ⟨task,found⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildWalk ProvableZdr.Gate.Proof.Extra.ChildTrack.resume_found) saved
  obtain ⟨before,was,space,files,_⟩ := frame.tasks.tasks tid task found
  have image := childExecutable_of_task frame.tasks.exe found was space
  obtain ⟨j,table,position⟩ := old tid r other (image ▸ gate) (context tid r other saved)
  have bytes (a bs) : taskBytes u tid a bs ↔ taskBytes s tid a bs := by
    simp only [taskBytes,taskByte,found,was,Option.bind_eq_bind,Option.bind_some,space,
      KernelData.space?,frame.stored.spaces,frame.stored.backing]
  refine ⟨j,?_,by simpa only [ArmPosition,ArmRegs.holds,InRegion,bytes] using position⟩
  obtain ⟨prior,tab,fi,fo,a,b,input,output,row,rest⟩ := table
  cases Option.some.inj (was.symm.trans row)
  exact ⟨task,tab,fi,fo,a,b,input,output,found,by
    simpa only [files,KernelData.fileTable?,frame.rows.tables,frame.rows.opened] using rest⟩

/-- In a quiet user-to-user switch, the outgoing task's parked context is
the real CPU capture and the incoming task restores its stored context.
The same resume view also holds for every task off both CPUs. -/
theorem parked_switch_views {s u : KernelState} {fromTid toTid outgoing incoming saved es}
    (mi : MachineInv s) (different : fromTid ≠ toTid) (current : s.external.current = some fromTid)
    (fromTask : s.external.task? fromTid = some outgoing) (runs : outgoing.phase = .user)
    (toTask : s.external.task? toTid = some incoming) (parked : incoming.phase = .parked saved)
    (quiet : incoming.signalPending = false) (groupLives : (s.external.process? incoming.process).bind (·.groupExit) = none)
    (step : Engine.step P s (.schedule toTid) = .next u es) :
    (∀ tid, taskResume? u tid = taskResume? s tid) ∧
    u.external.task? fromTid = some {Rseq.scheduleRefresh outgoing with phase := .parked (Machine.ThreadContext.capture s)} ∧
    u.external.task? toTid = some {incoming with phase := .user} := by
  let prev := {Rseq.scheduleRefresh outgoing with phase := Task.Phase.parked (Machine.ThreadContext.capture s)}
  let k := {s.external.setTask fromTid prev with current := some toTid}
  let new := {incoming with phase := Task.Phase.user}
  let next : KernelState := {saved.installUser s with external := k.setTask toTid new}
  have selected : next.external.current = some toTid := rfl
  have atIn : next.external.task? toTid = some new := by simp [next,task?_setTask]
  have atOut : next.external.task? fromTid = some prev := by
    change (k.setTask toTid new).task? fromTid = _
    rw [task?_setTask,ite_eq_right (Ne.symm different)]
    change (s.external.setTask fromTid prev).task? fromTid = _
    simp [task?_setTask]
  have delivery : Engine.deliverSignals P next toTid [] = .next u es :=
    parked_switch_delivery different current fromTask runs toTask parked groupLives step
  have flag := mi.childCalls.refresh mi.procs.choose_spec.tasks toTask
  have keep := VM.deliverSignals_quiet (s := next) (t := toTid) (p := P)
    (by simp [atIn]; exact quiet) (by simp [atIn,new,flag]) [] none
  have eq := (Step.Result.next.inj (keep.symm.trans delivery)).1
  have capture : Machine.ThreadContext.capture next = saved := rfl
  refine ⟨?_,eq ▸ atOut,eq ▸ atIn⟩
  intro tid
  rw [←eq]
  by_cases which : tid = fromTid
  · subst tid
    simp [taskResume?,atOut,fromTask,runs,current,prev]
  by_cases chosen : tid = toTid
  · subst tid
    simp [taskResume?,atIn,new,toTask,parked,selected,capture]
  have untouched : next.external.task? tid = s.external.task? tid := by
    change (k.setTask toTid new).task? tid = _
    rw [task?_setTask,ite_eq_right (Ne.symm chosen)]
    change (s.external.setTask fromTid prev).task? tid = _
    rw [task?_setTask,ite_eq_right (Ne.symm which)]
  cases hit : s.external.task? tid with
  | none => simp [taskResume?,untouched,hit]
  | some t =>
    cases phase : t.phase <;> simp [taskResume?,untouched,hit,phase,current,selected,Ne.symm chosen,Ne.symm which]

/-- A quiet context switch preserves the physical pre-exec setup. -/
theorem childSetup_parked_switch {s u : KernelState} {fromTid toTid outgoing incoming saved es}
    (mi : MachineInv s) (old : ChildSetup s) (different : fromTid ≠ toTid) (current : s.external.current = some fromTid)
    (fromTask : s.external.task? fromTid = some outgoing) (runs : outgoing.phase = .user)
    (toTask : s.external.task? toTid = some incoming) (parked : incoming.phase = .parked saved)
    (quiet : incoming.signalPending = false) (groupLives : (s.external.process? incoming.process).bind (·.groupExit) = none)
    (step : Engine.step P s (.schedule toTid) = .next u es) : ChildSetup u := by
  have views := parked_switch_views mi different current fromTask runs toTask parked quiet groupLives step
  exact childSetup_schedule_of_saved mi old step (fun tid _ _ found => (views.1 tid) ▸ found)

/-- From an idle CPU the scheduler installs the parked task directly. Each
other task keeps its own row, resume view, address space and open descriptions. -/
theorem idle_parked_views {s u : KernelState} {tid task saved es} (mi : MachineInv s)
    (idle : s.external.current = none) (found : s.external.task? tid = some task)
    (parked : task.phase = .parked saved) (quiet : task.signalPending = false)
    (groupLives : (s.external.process? task.process).bind (·.groupExit) = none)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    (∀ id, taskResume? u id = taskResume? s id) ∧
    u.external.task? tid = some {task with phase := .user} ∧ ∀ id, id ≠ tid → PeerView s u id := by
  obtain ⟨_,rfl⟩ := TwoProcessFrame.schedule_idle_parked idle found parked quiet
    (mi.childCalls.refresh mi.procs.choose_spec.tasks found) groupLives step
  let k := ({s.external with current := some tid} : KernelData).setTask tid {task with phase := .user}
  let next : KernelState := {saved.installUser s with external := k}
  have active : next.external.task? tid = some {task with phase := .user} := by simp [next,k,task?_setTask]
  have selected : next.external.current = some tid := rfl
  have capture : Machine.ThreadContext.capture next = saved := rfl
  have off {id} (other : id ≠ tid) : next.external.task? id = s.external.task? id := by
    change (({s.external with current := some tid} : KernelData).setTask tid _).task? id = _
    rw [task?_setTask,ite_eq_right (Ne.symm other)]
    rfl
  have same (id) : taskResume? next id = taskResume? s id := by
    by_cases eq : id = tid
    · subst id
      simp [taskResume?,active,selected,capture,found,parked]
    · cases row : s.external.task? id with
      | none => simp [taskResume?,off eq,row]
      | some old => cases phase : old.phase <;> simp [taskResume?,off eq,row,phase,selected,idle,Ne.symm eq]
  refine ⟨same,active,?_⟩
  intro id other
  refine ⟨off other,same id,?_,?_,fun _ => rfl,fun _ => rfl,fun _ _ _ hit _ => hit⟩
  · intro a
    change taskByte next id a = _
    simp only [taskByte,off other]
    rfl
  · change childExecutable next id = _
    simp only [childExecutable,off other]
    rfl

/-- A quiet parked task can start on an idle CPU or replace a different
running user task. In the latter case the CPU saves the outgoing context. -/
inductive QuietParkedSwitch (s : KernelState) : Decision → Prop where
  | park {fromTid toTid outgoing incoming saved} :
      fromTid ≠ toTid → s.external.current = some fromTid →
      s.external.task? fromTid = some outgoing → outgoing.phase = .user →
      s.external.task? toTid = some incoming → incoming.phase = .parked saved →
      incoming.signalPending = false → (s.external.process? incoming.process).bind (·.groupExit) = none →
      QuietParkedSwitch s (.schedule toTid)
  | idle {tid task saved} : s.external.current = none → s.external.task? tid = some task →
      task.phase = .parked saved → task.signalPending = false →
      (s.external.process? task.process).bind (·.groupExit) = none → QuietParkedSwitch s (.schedule tid)

theorem QuietParkedSwitch.childSetup {s u d es} (switch : QuietParkedSwitch s d)
    (mi : MachineInv s) (old : ChildSetup s) (step : Engine.step P s d = .next u es) : ChildSetup u := by
  cases switch with
  | park different current fromTask runs toTask parked quiet groupLives =>
    exact childSetup_parked_switch mi old different current fromTask runs toTask parked quiet groupLives step
  | idle idle found parked quiet groupLives =>
    have views := idle_parked_views mi idle found parked quiet groupLives step
    exact childSetup_schedule_of_saved mi old step (fun tid _ _ hit => (views.1 tid) ▸ hit)

end ProvableZdr.Gate.Proof.Extra.ChildTrack
