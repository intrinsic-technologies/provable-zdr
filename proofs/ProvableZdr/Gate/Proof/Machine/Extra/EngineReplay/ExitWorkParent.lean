import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitWorkHistory
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentWait

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs

private theorem pendingRow {s tid status} (pending : PendingWork tid s status) :
    ∃ t work, s.external.task? tid = some t ∧ t.phase = .exiting work ∧ work.status = status := by
  obtain ⟨t,row,hit⟩ := Option.bind_eq_some_iff.mp pending
  obtain ⟨work,found,code⟩ := Option.map_eq_some_iff.mp hit
  refine ⟨t,work,row,?_,code⟩
  cases ph : t.phase <;> simp [Task.exitWork,ph] at found
  cases found
  rfl

/-- On either of the waits available to PID 1 with a child present, only PID 1's
task row changes. -/
theorem parentResumeTask (waits : Pid1ChildWaits) {h s w answers u es tid t}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (other : tid ≠ pid1)
    (row : s.external.task? tid = some t) (step : Engine.step P s (.resume pid1 answers) = .next u es) :
    u.external.task? tid = some t := by
  obtain ⟨_,_,task,entry,wait,_,_,found,blocked,_,_,_⟩ := (KernelFrame.resume src.machine step).trace
  rcases waits inv src other row found blocked with ⟨sl,rfl⟩ | ⟨tg,a,us,rfl⟩
  · obtain ⟨time,kernel,_⟩ := Contracts.Reply.release_sleep_kernel inv rfl found blocked
      (pid1_resume_off_cpu found blocked step) step
    rw [kernel, task?_setTask, ite_eq_right (Ne.symm other)]
    exact row
  · obtain ⟨next,_,scan⟩ := pid1WaitScan src other row found blocked step
    obtain ⟨shape,_⟩ := scan_shape found scan step
    simpa only [shape,task?_edit,ite_eq_right (Ne.symm other)] using row

/-- Scheduling PID 1 while the child is exiting keeps the child's complete task row. -/
theorem parentScheduleExitingTask {s u es tid t work}
    (mi : MachineInv s) (other : tid ≠ pid1) (row : s.external.task? tid = some t)
    (ph : t.phase = .exiting work) (step : Engine.step P s (.schedule pid1) = .next u es) :
    u.external.task? tid = some t := by
  obtain ⟨_,facts⟩ := mi.procs
  obtain ⟨pt,found,proc,_,_⟩ := mi.pid1.pid1Process.task
  obtain ⟨g,gfound,alive,_,_⟩ := mi.pid1.pid1Process.group
  have group : (s.external.process? pt.process).bind (·.groupExit) = none := by
    rw [proc,gfound]; simp [alive]
  have settled := mi.pid1.settled pt found
  have signals := mi.pid1.pid1Quiet.not_pending found
  by_cases current : s.external.current = some pid1
  · obtain ⟨rfl,_⟩ := schedule_current current step
    exact row
  cases sel : s.external.current with
  | some x =>
    cases current_engine facts other row current sel
    obtain ⟨_,_,_,rfl⟩ := schedule_from_exiting sel row ph other found settled.phase signals settled.notify group step
    rw [task?_setTask,ite_eq_right (Ne.symm other)]
    exact row
  | none =>
    obtain ⟨ref,registered,same⟩ := taskAt?_of_task? found
    subst same
    have scheduled : Engine.schedule P s pid1 = .next u es := by
      simpa only [Engine.step,facts.noNotification,Option.isSome_none,Bool.and_false,Bool.false_eq_true,ite_false] using step
    have good := settled.phase
    cases phase : ref.task.phase with
    | parked ctx =>
      obtain ⟨_,rfl⟩ := TwoProcessFrame.schedule_idle_parked sel found phase signals settled.notify group step
      rw [task?_setTask,ite_eq_right (Ne.symm other)]
      exact row
    | blocked _ _ | user | syscall _ | trapped _ => simp [Engine.schedule,Id.run,registered,sel,phase,group] at scheduled
    | starting _ _ | interrupted _ _ | exiting _ | exec => rw [phase] at good; exact good.elim

/-- The only remaining skipped edge for an already exiting child is a PID-1 syscall reply. -/
def ParentReplyKeepsPending : Prop :=
  ∀ {h s w tid status answers u es}, Invariant installed h s w → SourceFacts h s →
    tid ≠ pid1 → s.external.current = some pid1 → PendingWork tid s status →
    Engine.step P s (.reply answers) = .next u es → PendingWork tid u status

theorem currentPendingWork (waits : Pid1ChildWaits) (replies : ParentReplyKeepsPending)
    {h s w i q run joint last status} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (rec : Recorded h i q run joint) (cur : Current h i q run.tid)
    (seen : run.steps.getLast? = some last) (pending : PendingWork run.tid last.after status) :
    PendingWork run.tid s status := by
  obtain ⟨pre,tail,eq,skip⟩ := rec.lastSelectedSuffix inv cur seen
  have atI : h[pre.length]? = some last := by rw [eq,List.append_assoc]; simp
  have lo := ((inv.endpoint.refined.attempts.processes i q rec.attempt).child run.tid rec.channels.1).1
  have other : run.tid ≠ pid1 := fun eq => by rw [eq] at lo; exact Nat.lt_irrefl 1 lo
  apply (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.reached_suffix_preserves)
    inv.reached (fun z => PendingWork run.tid z status) atI pending
  intro j x later pos old
  have member : x ∈ tail := by
    have p := pos
    rw [eq,List.getElem?_append_right (by simp; omega)] at p
    exact List.mem_of_getElem? p
  have cut : h = h.take j ++ x :: h.drop (j+1) := by
    obtain ⟨lt,eq'⟩ := List.getElem?_eq_some_iff.mp pos
    rw [← eq',← List.drop_eq_getElem_cons lt]; exact (List.take_append_drop j h).symm
  obtain ⟨v,invAt⟩ := inv.prefix j x pos
  have held := src.past cut
  have srcAt : SourceFacts (h.take j) x.before := ⟨held.1.1,held.1.2,by
    intro front e rest eq'
    exact src.past (tail := rest ++ x :: h.drop (j+1)) (cut.trans (by rw [eq']; simp))⟩
  have step := reached_edge_step inv.reached (List.mem_of_getElem? pos)
  obtain ⟨t,work,found,phase,code⟩ := pendingRow old
  have out := ((invAt.endpoint.refined.lifetime.domain.task run.tid
    (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))).resolve_left other).symm
  cases act : x.actor with
  | none => exact (actorlessWorkCode run.tid srcAt.machine act step).trans old
  | some a =>
    rcases ProvableZdr.Gate.Proof.Frame.actor_of_lifetime invAt out step act with parent | engine
    · subst a
      obtain ⟨b,d,u,es⟩ := x
      cases d with
      | reply answers => exact replies invAt srcAt other act old step
      | run inputs => exact (parentRunWorkCode srcAt.machine other act step).trans old
      | schedule target | resume target _ =>
        cases Option.some.inj act
        have kept : u.external.task? run.tid = some t := by
          first | exact parentScheduleExitingTask srcAt.machine other found phase step
                | exact parentResumeTask waits invAt srcAt other found step
        simp only [PendingWork,kept,Option.bind_some,Task.exitWork,phase,Option.map_some,code]
      | externalPipeEnd _ | reapExternal _ | network _ _ | trigger _ _ => contradiction
    · subst a
      have impossible := (own_actor_selected x _ act).symm.trans (skip x member)
      contradiction

end ProvableZdr.Gate.Proof.Extra.EngineReplay
