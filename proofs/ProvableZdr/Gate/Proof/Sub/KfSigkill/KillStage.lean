import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillWalk

/-! # `RowFrame` through the staging of a group exit

`startGroupExitMembers` (a fatal signal, `Exit.fatal`) and `commitGroup` (`exit_group`) mark the
group and run `Exit.beginThread` over its members. For the child `t`:

* if the group is another one, `t`'s group is untouched and `t`'s task changes at most by a raised
  shared-signal wake (`retargetSignals`);
* if it is `t`'s group, `t` is a member (it leads its group, `KillRow`), so it ends with exit work
  (`fold_exiting`), and an exiting `t` asks nothing of its group. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Walk

/-- The task half of `RowFrame`. -/
def TaskFrame (k u : KernelData) (t : Tid) : Prop :=
  ∀ x, u.task? t = some x → ∃ y, k.task? t = some y ∧ TaskStep y x

theorem TaskFrame.refl (k : KernelData) (t : Tid) : TaskFrame k k t := fun x f => ⟨x, f, .refl x⟩

theorem TaskFrame.trans {k m u : KernelData} {t : Tid} (a : TaskFrame k m t) (b : TaskFrame m u t) :
    TaskFrame k u t := fun x f => by
  obtain ⟨y, w, s1⟩ := b x f
  obtain ⟨z, wz, s2⟩ := a y w
  exact ⟨z, wz, s2.trans s1⟩

theorem TaskFrame.of_tasks {k u : KernelData} {t : Tid} (tasks : u.tasks = k.tasks) : TaskFrame k u t :=
  fun x f => ⟨x, by simpa only [KernelData.task?, tasks] using f, .refl x⟩

/-- `t` is exiting, if present. -/
def Exiting (k : KernelData) (t : Tid) : Prop := ∀ x, k.task? t = some x → x.exitWork.isSome = true

theorem retarget_processes (k : KernelData) (tid : Tid) (task : Task) (mask : BitVec 64) :
    (k.retargetSignals tid task mask).processes = k.processes :=
  congrArg Prod.fst ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.retarget_processView)
    k tid task mask)

theorem process?_retarget (k : KernelData) (tid : Tid) (task : Task) (mask : BitVec 64) (q : ProcessId) :
    (k.retargetSignals tid task mask).process? q = k.process? q := by
  simp only [KernelData.process?, retarget_processes]

private theorem wake_step (x : Task) : TaskStep x {x with sharedSignalWake := true} :=
  ⟨rfl, rfl, fun live => ⟨by simpa [Task.exitWork] using live, fun _ => rfl⟩⟩

theorem RowFrame.retarget (k : KernelData) (t tid : Tid) (task : Task) (mask : BitVec 64) :
    RowFrame k (k.retargetSignals tid task mask) t :=
  Procs.retarget_invariant (fun v => RowFrame k v t)
    (fun _ id h => h.trans (RowFrame.modifyTask id _ wake_step)) k tid task mask (.refl k t)

private theorem retarget_work (k : KernelData) (tid : Tid) (task : Task) (mask : BitVec 64) (t : Tid) :
    ((k.retargetSignals tid task mask).task? t).map Task.exitWork = (k.task? t).map Task.exitWork :=
  Procs.retarget_invariant (fun v => (v.task? t).map Task.exitWork = (k.task? t).map Task.exitWork)
    (fun v id h => by
      rw [← h, task?_modifyTask]
      split
      · rename_i eq
        subst eq
        rw [Option.map_map]
        rfl
      · rfl) k tid task mask rfl

private theorem exiting_step (y : Task) (work : Task.ExitWork) :
    TaskStep y (Rseq.clear {y with phase := .exiting work, pendingSignals := []}) :=
  ⟨rfl, rfl, fun live => by simp [Rseq.clear, Task.exitWork] at live⟩

theorem TaskFrame.beginThread (k : KernelData) (t id : Tid) (task : Task) (st : ExitStatus) (pf : Bool) :
    TaskFrame k (Exit.beginThread k id task st pf) t := by
  unfold Exit.beginThread
  dsimp only [Id.run, bind, pure]
  split
  · exact .refl _ _
  · have r : TaskFrame k (k.retargetSignals id task (~~~task.blockedSignals)) t :=
      (RowFrame.retarget k t id task _).task
    repeat' split
    all_goals first
      | exact TaskFrame.trans r (RowFrame.modifyTask id _ (fun y => exiting_step y _)).task
      | exact (TaskFrame.trans r (RowFrame.modifyTask id _ (fun y => exiting_step y _)).task).trans
          (TaskFrame.of_tasks rfl)

theorem beginThread_process_other (k : KernelData) (id : Tid) (task : Task) (st : ExitStatus) (pf : Bool)
    {q : ProcessId} (ne : task.process ≠ q) :
    (Exit.beginThread k id task st pf).process? q = k.process? q := by
  unfold Exit.beginThread
  dsimp only [Id.run, bind, pure]
  split
  · rfl
  · repeat' split
    all_goals first
      | exact process?_retarget k id task _ q
      | (rw [Procs.process?_modifyProcess, if_neg ne]; exact process?_retarget k id task _ q)

/-- One step keeps `t` exiting. -/
private theorem step_exiting (v : KernelData) (t id : Tid) (task : Task) (st : ExitStatus)
    (old : Exiting v t) : Exiting (Exit.beginThread v id task st false) t := by
  intro x found
  obtain ⟨y, was, pr, bl, step⟩ := TaskFrame.beginThread v t id task st false x found
  cases hx : x.exitWork with
  | some _ => rfl
  | none => exact absurd (old y was) (by rw [(step hx).1]; decide)

/-- One step for another task keeps `t`'s exit work. -/
private theorem step_other (v : KernelData) (t id : Tid) (task : Task) (st : ExitStatus) (ne : id ≠ t) :
    ((Exit.beginThread v id task st false).task? t).map Task.exitWork = (v.task? t).map Task.exitWork := by
  unfold Exit.beginThread
  dsimp only [Id.run, bind, pure]
  split
  · rfl
  · have r := retarget_work v id task (~~~task.blockedSignals) t
    repeat' split
    all_goals first
      | (rw [task?_modifyTask, if_neg ne]; exact r)
      | (change (((v.retargetSignals id task (~~~task.blockedSignals)).modifyTask id _).task? t).map _ = _
         rw [task?_modifyTask, if_neg ne]; exact r)

private theorem exiting_modify (v : KernelData) (t : Tid) (w : Task.ExitWork) :
    Exiting (v.modifyTask t (fun y => Rseq.clear {y with phase := .exiting w, pendingSignals := []})) t := by
  intro x found
  rw [task?_modifyTask, if_pos rfl] at found
  obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp found
  rfl

/-- `t`'s own step leaves it exiting, when its stale row has `t`'s current exit work. -/
private theorem step_self (v : KernelData) (t : Tid) (task : Task) (st : ExitStatus)
    (work : ∀ x, v.task? t = some x → x.exitWork = task.exitWork) :
    Exiting (Exit.beginThread v t task st false) t := by
  unfold Exit.beginThread
  dsimp only [Id.run, bind, pure]
  split
  · rename_i some_
    intro x found
    rw [work x found]
    exact some_
  · repeat' split
    all_goals exact exiting_modify _ _ _

theorem threadsInOrder_mem {k : KernelData} {pid : ProcessId} {e : Tid × Task}
    (mem : e ∈ k.threadsInOrder pid) : k.task? e.1 = some e.2 ∧ e.2.process = pid := by
  unfold KernelData.threadsInOrder at mem
  obtain ⟨listed, grouped⟩ := List.mem_filter.mp (List.mem_mergeSort.mp mem)
  exact ⟨by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed, by simpa using grouped⟩

theorem threadsInOrder_of_task {k : KernelData} {t : Tid} {x : Task} (found : k.task? t = some x) :
    (t, x) ∈ k.threadsInOrder x.process := by
  unfold KernelData.threadsInOrder
  refine List.mem_mergeSort.mpr (List.mem_filter.mpr ⟨?_, by simp⟩)
  exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr
    (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using found)

/-- The member fold leaves a member `t` exiting. -/
theorem fold_exiting (t : Tid) (x0 : Task) (st : ExitStatus) {xs : List (Tid × Task)}
    (rows : ∀ e ∈ xs, e.1 = t → e.2 = x0) (mem : (t, x0) ∈ xs)
    (v : KernelData) (same : ∀ x, v.task? t = some x → x.exitWork = x0.exitWork) :
    Exiting (xs.foldl (fun w (e : Tid × Task) => Exit.beginThread w e.1 e.2 st false) v) t := by
  induction xs generalizing v with
  | nil => cases mem
  | cons e rest ih =>
    rw [List.foldl_cons]
    have keep : ∀ (w : KernelData), Exiting w t →
        Exiting (rest.foldl (fun w (e : Tid × Task) => Exit.beginThread w e.1 e.2 st false) w) t := by
      intro w ex
      clear ih mem same rows
      induction rest generalizing w with
      | nil => exact ex
      | cons e' rest' ih' =>
        rw [List.foldl_cons]
        exact ih' _ (step_exiting w t e'.1 e'.2 st ex)
    by_cases here : e.1 = t
    · have row : e.2 = x0 := rows e (List.mem_cons_self ..) here
      obtain ⟨id, task⟩ := e
      simp only at here row
      subst here row
      exact keep _ (step_self v _ _ st same)
    · have later : (t, x0) ∈ rest := by
        rcases List.mem_cons.mp mem with eq | tail
        · exact absurd (by rw [← eq]) here
        · exact tail
      refine ih (fun e' m' => rows e' (List.mem_cons_of_mem _ m')) later _ ?_
      intro x found
      have eq := step_other v t e.1 e.2 st here
      rw [found] at eq
      cases prev : v.task? t with
      | none => rw [prev] at eq; cases eq
      | some y =>
        rw [prev] at eq
        exact (Option.some.inj eq).trans (same y prev)

/-- The member fold changes tasks only as `TaskFrame` allows. -/
theorem fold_task (t : Tid) (st : ExitStatus) (xs : List (Tid × Task)) (v : KernelData) :
    TaskFrame v (xs.foldl (fun w (e : Tid × Task) => Exit.beginThread w e.1 e.2 st false) v) t := by
  induction xs generalizing v with
  | nil => exact .refl _ _
  | cons e rest ih =>
    rw [List.foldl_cons]
    exact (TaskFrame.beginThread v t e.1 e.2 st false).trans (ih _)

/-- The member fold of group `pid` leaves the other groups alone. -/
theorem fold_process_other (pid q : ProcessId) (ne : pid ≠ q) (st : ExitStatus) (xs : List (Tid × Task))
    (members : ∀ e ∈ xs, e.2.process = pid) (v : KernelData) :
    (xs.foldl (fun w (e : Tid × Task) => Exit.beginThread w e.1 e.2 st false) v).process? q = v.process? q := by
  induction xs generalizing v with
  | nil => rfl
  | cons e rest ih =>
    rw [List.foldl_cons, ih (fun e' m' => members e' (List.mem_cons_of_mem _ m'))]
    exact beginThread_process_other v e.1 e.2 st false
      (by rw [members e (List.mem_cons_self ..)]; exact ne)

/-- The staging of `pid`'s group exit from a kernel `k1` with `k`'s tasks that marks only `pid`. -/
theorem RowFrame.stage {k k1 : KernelData} {t : Tid} (row : KillRow k t) (pid : ProcessId) (st : ExitStatus)
    (tasks : k1.tasks = k.tasks)
    (marked : pid ≠ t.toProcessId → k1.process? t.toProcessId = k.process? t.toProcessId) :
    RowFrame k ((k.threadsInOrder pid).foldl
      (fun w (e : Tid × Task) => Exit.beginThread w e.1 e.2 st false) k1) t where
  task := (TaskFrame.of_tasks tasks).trans (fold_task t st _ k1)
  group x found live := by
    by_cases mine : pid = t.toProcessId
    · obtain ⟨y, was, step⟩ := ((TaskFrame.of_tasks (t := t) tasks).trans (fold_task t st _ k1)) x found
      have lead := (row y was).1
      have ex := fold_exiting t y st (xs := k.threadsInOrder pid)
        (fun e m h => by
          obtain ⟨hit, _⟩ := threadsInOrder_mem m
          rw [h, was] at hit
          exact (Option.some.inj hit).symm)
        (by rw [mine, ← lead]; exact threadsInOrder_of_task was)
        k1 (fun z hz => by
          rw [show k1.task? t = k.task? t by simp only [KernelData.task?, tasks], was] at hz
          cases hz; rfl) x found
      rw [live] at ex
      cases ex
    · rw [fold_process_other pid _ mine st _ (fun e m => (threadsInOrder_mem m).2) k1, marked mine]

/-- `startGroupExitMembers` of `pid`'s group with `k`'s members. -/
theorem RowFrame.startGroupExit {k : KernelData} {t : Tid} (row : KillRow k t) (pid : ProcessId)
    (proc : Process) (status : ExitStatus) :
    RowFrame k (startGroupExitMembers k pid proc status (k.threadsInOrder pid)) t := by
  unfold startGroupExitMembers
  dsimp only
  refine ⟨?_, ?_⟩
  · exact (RowFrame.stage row pid _ (by rfl)
      (fun ne => by rw [Procs.process?_modifyProcess, if_neg ne]; rfl)).task
  · exact (RowFrame.stage row pid _ (by rfl)
      (fun ne => by rw [Procs.process?_modifyProcess, if_neg ne]; rfl)).group

/-- A fatal signal or loader death of the caller's group (`Exit.fatal`): with PID 1's task in
namespace init as a peer, it stages the group exit (`fatal_run_with_peer`). The template is
`Frame.Publication.Rows.fatal`. -/
theorem KillAt.fatal {base : KernelData} {t : Tid} {c last : Context} {caller : Task} {status value}
    (prior : KillAt base t c.kernel) (ready : Files.DeliveryReady c.kernel)
    (hit : c.kernel.currentTask? = some caller)
    (ran : (Exit.fatal caller.process status).run c = .ok (value, last)) : KillAt base t last.kernel := by
  by_cases init : caller.process = .namespaceInit
  · unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, init, ready.root] at ran
    contradiction
  have ok : caller.process.requireNotGlobalInit c.kernel.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit, init]
  cases grp : c.kernel.process? caller.process with
  | none =>
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, ok, liftRequire,
      StateT.run_pure, Files.commit_group_eq, grp] at ran
    contradiction
  | some p =>
    obtain ⟨t', present, identity⟩ := Option.map_eq_some_iff.mp ready.init
    have peer := ChildKept.fewer_threads present (fun eq => init (eq.symm.trans identity))
    rw [fatal_run_with_peer status grp (Nat.ne_of_lt peer) ok] at ran
    cases ran
    exact prior.frame (RowFrame.startGroupExit prior.row _ _ _)

end ProvableZdr.Gate.Proof.KfSigkill
