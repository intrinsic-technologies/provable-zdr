import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.DirectRun
import ProvableZdr.Gate.Proof.MachineProcsRun

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

/-- A retry can change the selected task's phase temporarily. Its other fields
and every other task row remain available at the next attempt. -/
private structure RetryRows (initial : KernelData) (tid : Tid) (task : Task) (k : KernelData) : Prop where
  selected : k.current = some tid
  taskAt : ∃ ph, k.task? tid = some {task with phase := ph}
  other : ∀ id, id ≠ tid → k.task? id = initial.task? id
  nsm : k.drivers.nsmRequests = initial.drivers.nsmRequests

private theorem RetryRows.tables {k u : KernelData} {j tid task} (rows : RetryRows j tid task k)
    (cur : u.current = k.current) (tab : u.tasks = k.tasks) (ns : u.drivers.nsmRequests = k.drivers.nsmRequests) :
    RetryRows j tid task u :=
  ⟨cur.trans rows.selected, by simpa only [KernelData.task?,tab] using rows.taskAt,
    fun id diff => by simpa only [KernelData.task?,tab] using rows.other id diff,ns.trans rows.nsm⟩

private theorem RetryRows.resume {j k tid task} (rows : RetryRows j tid task k) :
    RetryRows j tid task (k.modifyTask tid fun t => {t with phase := .user}) := by
  obtain ⟨ph,found⟩ := rows.taskAt
  refine ⟨rows.selected,⟨.user,?_⟩,?_,rows.nsm⟩
  · simp [task?_modifyTask,found]
  · intro id diff
    simpa only [task?_modifyTask,ite_eq_right (Ne.symm diff)] using rows.other id diff

private theorem completedRows {s u : KernelState} {tid i} (ref : KernelData.UserExecution s.external tid)
    (done_ : Attempt.run P s ref i = .completed u) :
    (∀ id, u.external.task? id = s.external.task? id) ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
  have before := TaskAt.lookup ref.toTaskAt
  have base : RetryRows s.external tid ref.task s.external :=
    ⟨ref.selected,⟨ref.task.phase,before⟩,fun _ _ => rfl,rfl⟩
  have rows : RetryRows s.external tid ref.task u.external := by
    apply Procs.attempt_invariant _ tid _ _ _ i ref (.inl done_) base
    · intro a b stamp fault raw held
      obtain ⟨back,unchanged | ⟨selected,t,trap,sel,found,_,after⟩⟩ :=
        (generatedPlatformFrame a b stamp fault raw).changes
      · rw [unchanged]; exact held.tables rfl rfl rfl
      · have same : tid = selected := Option.some.inj (held.selected.symm.trans sel)
        subst selected
        obtain ⟨ph,atTask⟩ := held.taskAt
        change a.external.task? tid = some t at found
        cases Option.some.inj (atTask.symm.trans found)
        rw [after]
        refine ⟨held.selected,⟨.trapped trap,by simp [task?_setTask]⟩,?_,held.nsm⟩
        intro other diff
        rw [task?_setTask,if_neg (Ne.symm diff)]
        exact held.other other diff
    · intro k v trap t held _ _ repaired
      unfold Attempt.repairWrite? at repaired
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at repaired
      obtain ⟨_,_,_,_,_,_,_,_,_,copy,rfl⟩ := repaired
      unfold KernelData.copyFilePage at copy
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
      obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
      apply RetryRows.resume
      exact held.tables rfl rfl rfl
    · intro k v trap fails t held _ _ growth
      obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some growth
      apply RetryRows.resume
      unfold StackGrowth.grow
      split <;> exact held.tables rfl rfl rfl
  refine ⟨?_,rows.nsm⟩
  intro id
  by_cases eq : id = tid
  · subst id
    obtain ⟨ph,atTask⟩ := rows.taskAt
    have active := (run_completed_user done_).1
    rw [atTask,Option.map_some] at active
    have old : ref.task.phase = .user := Procs.user_of_isUser ref.user
    rw [atTask,before]
    obtain rfl : ph = ref.task.phase := (Option.some.inj active).trans old.symm
    rfl
  · exact rows.other id eq

/-- A completed child instruction with the user-entry latch clear, including
successful retries after a copy-on-write fault or stack growth. -/
def CompletedChildRun (j : KernelState) (i : StepInputs) : Prop :=
  ∃ tid, tid ≠ pid1 ∧ ∃ (ref : KernelData.UserExecution j.external tid) (u : KernelState),
    j.external.userExecution? tid = some ref ∧ Attempt.run P j ref i = .completed u ∧
    u.Current_Event = .No_Event ∧ TrapRetryUser P tid i.tsc i.pageFaultPresent

theorem completedChildStep {h j w finish i es} (inv : Invariant installed h j w) (mi : MachineInv j)
    (held : EngineReplay h j) (completed : CompletedChildRun j i) (step : Engine.step P j (.run i) = .next finish es) :
    EngineReplay (h ++ [⟨j,.run i,finish,es⟩]) finish := by
  obtain ⟨tid,child,ref,u,found,done_,event,retry⟩ := completed
  have actual : Engine.step P j (.run i) = .next u [] := by
    simp [Engine.step,ref.selected,found,done_]
  obtain ⟨same,silent⟩ := Step.Result.next.inj (step.symm.trans actual)
  subst finish es
  let e := Edge.mk j (.run i) u []
  obtain ⟨tasks,ns⟩ := completedRows ref done_
  have frame := ChildKept.attempt generatedPlatformFrame i ref (.inl done_)
  obtain ⟨_,groups,_⟩ := Files.attempt_processes generatedPlatformFrame i ref (.inl done_)
  have mon := monitorAtSilent (h := h) (e := e) rfl rfl ns
  have owner := ((inv.endpoint.refined.lifetime.domain.task tid
    (Std.TreeMap.mem_iff_isSome_getElem?.mpr ref.present)).resolve_left child).symm
  have attempts := congrArg Monitor.attempts mon
  have active := congrArg Monitor.active mon
  apply retainedStep (e := e) inv held attempts active
  · rw [outstandingChild_snoc]; rfl
  · intro id window
    exact ignoredCut window (by rfl) (noDeliveryOfRows rfl (tasks _) (by simp only [e,KernelData.process?,groups]))
  · exact fun _ => rfl
  · intro id t _ row alive image
    have early := (tasks id).symm.trans row
    refine ⟨t,early,alive,?_,unkilled_congr (by simp only [e,KernelData.process?,groups]),
      fun ctx phase => ⟨ctx,phase⟩⟩
    simpa only [e,childExecutable,row,early,Option.bind_some,frame.exe] using image
  · intro id _ picked
    have who := Option.some.inj (ref.selected.symm.trans (beq_iff_eq.mp picked))
    exact who ▸ owner
  · intro idx q run joint b req weights loaded past solo _ cur _ p source
    have who := Option.some.inj (owner.symm.trans cur.2.1)
    subst tid
    obtain ⟨_,procs⟩ := mi.procs
    have clear : NoChildNotification e :=
      ⟨procs.noNotification,(procs.attempt generatedPlatformFrame i ref (.inl done_)).1.noNotification⟩
    have picked : ChildSink.selected run.tid e = true := by simp [ChildSink.selected,e,ref.selected]
    obtain ⟨next,walk,post⟩ := advanceLiveRun p source found clear retry (.inl ⟨done_,event⟩) step (by
      intro next _ caller
      obtain ⟨row,phase,_⟩ := Contracts.Attempt.ref_task caller
      have active := (run_completed_user done_).1
      change u.external.task? run.tid = some _ at row
      rw [row,Option.map_some,phase] at active
      cases active)
    exact ⟨_,next,by simpa only [appendSelected,e,List.filter_cons,picked,ite_true,List.filter_nil] using walk,
      by simpa only [appendSelected,e,List.filter_cons,picked,ite_true,List.filter_nil] using post⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay
