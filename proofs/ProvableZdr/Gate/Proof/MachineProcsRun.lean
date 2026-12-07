import ProvableZdr.Gate.Proof.MachineProcsRows
import ProvableZdr.Gate.Proof.MachineProcsGrowth
import ProvableZdr.Gate.Proof.MachineProcsTask
import ProvableZdr.Gate.Proof.Files.GeneratedFrame

/-! The process field across an accepted `run` decision, for either task. The generated
instruction steps, both in-attempt repairs and the syscall entry are covered here. An
unrepaired trap is returned at the state the kernel's trap handler starts from. -/

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs

theorem user_of_isUser {p : Task.Phase} (h : p.isUser = true) : p = .user := by
  cases p <;> first | rfl | (simp [Task.Phase.isUser] at h)

/-- Exception delivery leaves the running task for the kernel's trap handler. -/
theorem Facts.trap_task {k : KernelData} {child tid} {t : Task} (old : Facts k child)
    (found : k.task? tid = some t) (user : t.phase = .user) (trap : Trap) :
    Facts (k.setTask tid {t with phase := .trapped trap}) child := by
  apply old.setTask_view found
  · unfold rowView
    rw [user]
    rfl
  · exact .inl rfl

/-- One generated instruction step: backing writes, and possibly a delivered exception. -/
theorem Facts.generated {k u : KernelData} {child} (old : Facts k child)
    (step : Files.GeneratedExternal k u) : Facts u child := by
  obtain ⟨b,change⟩ := step.changes
  rcases change with rfl | ⟨tid,t,trap,_,found,user,rfl⟩
  · exact old.backing rfl
  · exact (old.backing (back := b) rfl).trap_task found user trap

theorem generated_current {k u : KernelData} (step : Files.GeneratedExternal k u) :
    u.current = k.current := by
  obtain ⟨b,change⟩ := step.changes
  rcases change with rfl | ⟨tid,t,trap,_,_,_,rfl⟩ <;> rfl

theorem copyFilePage_tables {k u : KernelData} {id page} (eq : k.copyFilePage id page = some u) :
    u.tasks = k.tasks ∧ u.current = k.current := by
  unfold KernelData.copyFilePage at eq
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at eq
  obtain ⟨_,_,⟨_,back⟩,_,rfl⟩ := eq
  exact ⟨rfl,rfl⟩

theorem grow_tables (k : KernelData) (id start count perm kind) :
    (StackGrowth.grow k id start count perm kind).tasks = k.tasks ∧
      (StackGrowth.grow k id start count perm kind).current = k.current := by
  constructor <;> (unfold StackGrowth.grow; split <;> rfl)

/-- The copy-on-write repair of a trapped write returns the task to user execution. -/
theorem Facts.repair_write {k u : KernelData} {child tid trap held} {t : Task} (old : Facts k child)
    (found : k.task? tid = some t) (phase : t.phase = .trapped held)
    (ran : Attempt.repairWrite? k tid trap = some u) : Facts u child ∧ u.current = k.current := by
  unfold Attempt.repairWrite? at ran
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ran
  obtain ⟨_,_,task,_,m,_,_,_,after,copy,rfl⟩ := ran
  obtain ⟨tasks,current⟩ := copyFilePage_tables copy
  have row : after.task? tid = some t := by simpa only [KernelData.task?,tasks] using found
  refine ⟨?_,current⟩
  apply (old.copyFilePage copy).modifyTask_view tid
  · intro t' found'
    cases Option.some.inj (row.symm.trans found')
    unfold rowView
    rw [phase]
    rfl
  · intro _ _
    exact .inl rfl

/-- Growing the stack below a trapped access also returns the task to user execution. -/
theorem Facts.grow_stack {k u : KernelData} {child tid trap fails held} {t : Task} (old : Facts k child)
    (found : k.task? tid = some t) (phase : t.phase = .trapped held)
    (ran : Attempt.growStack? k tid trap fails = some u) : Facts u child ∧ u.current = k.current := by
  unfold Attempt.growStack? at ran
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ran
  obtain ⟨_,_,task,_,tail⟩ := ran
  split at tail <;> try contradiction
  rename_i start count perm kind grow
  cases Option.some.inj tail
  obtain ⟨tasks,current⟩ := grow_tables k task.space start count perm kind
  have row : (StackGrowth.grow k task.space start count perm kind).task? tid = some t := by
    simpa only [KernelData.task?,tasks] using found
  refine ⟨?_,current⟩
  apply (old.grow task.space start count perm kind).modifyTask_view tid
  · intro t' found'
    cases Option.some.inj (row.symm.trans found')
    unfold rowView
    rw [phase]
    rfl
  · intro _ _
    exact .inl rfl

private def attemptedState : Attempt.Result → Option KernelState
  | .completed s | .syscall s | .trap _ s => some s
  | .gap _ | .reject => none

private theorem classified {s u : KernelState} {tid}
    (found : attemptedState (Attempt.classify tid s) = some u) : s = u := by
  unfold Attempt.classify at found
  repeat' first | exact Option.some.inj found | contradiction | split at found

/-- A classified trap is the trapped phase of the running task. -/
private theorem classified_trap {s u : KernelState} {tid trap}
    (h : Attempt.classify tid s = .trap trap u) :
    s = u ∧ ∃ t, s.external.task? tid = some t ∧ t.phase = .trapped trap := by
  unfold Attempt.classify at h
  split at h
  · cases h
  · cases found : s.external.task? tid with
    | none => simp [found] at h
    | some task =>
      simp only [found] at h
      cases phase : task.phase with
      | trapped held =>
        simp only [phase] at h
        cases h
        exact ⟨rfl,task,rfl,phase⟩
      | _ =>
        simp only [phase] at h
        repeat' first | cases h | split at h

/-- Thread a kernel predicate through the restarts of one instruction of task `tid`. Each
repair acts on that task in its trapped phase. -/
private theorem restarting_invariant (Q : KernelData → Prop) (tid : Tid)
    (generated : Files.GeneratedStepRelation (fun k u => Q k → Q u))
    (cow : ∀ {k u trap} {t : Task}, Q k → k.task? tid = some t → t.phase = .trapped trap →
      Attempt.repairWrite? k tid trap = some u → Q u)
    (stack : ∀ {k u trap fails} {t : Task}, Q k → k.task? tid = some t → t.phase = .trapped trap →
      Attempt.growStack? k tid trap fails = some u → Q u)
    (tsc : BitVec 64) (fault : Bool) (fuel : Nat) (s u : KernelState) (fail : Option Nat) (bits : List Bool)
    (found : attemptedState (Attempt.runRestarting P tid tsc fault fail (fun _ _ => {}) fuel bits s) = some u)
    (start : Q s.external) : Q u.external := by
  induction fuel generalizing s fail bits with
  | zero => contradiction
  | succ fuel ih =>
    rw [Attempt.runRestarting] at found
    split at found <;> try contradiction
    split at found <;> try contradiction
    rename_i after executed
    have first : Q after.external := generated (attemptState s bits) after tsc fault executed start
    cases k : Attempt.classify tid after with
    | reject => simp [k,attemptedState] at found
    | gap g => simp [k,attemptedState] at found
    | completed v =>
      have eq := classified (tid := tid) (s := after) (u := v) (by simp [k,attemptedState])
      simp only [k,attemptedState,Option.some.injEq] at found
      exact found ▸ eq ▸ first
    | syscall v =>
      have eq := classified (tid := tid) (s := after) (u := v) (by simp [k,attemptedState])
      simp only [k,attemptedState,Option.some.injEq] at found
      exact found ▸ eq ▸ first
    | trap trap stopped =>
      have eq := classified (tid := tid) (s := after) (u := stopped) (by simp [k,attemptedState])
      subst stopped
      obtain ⟨_,t,row,phase⟩ := classified_trap k
      rw [k] at found
      dsimp only at found
      split at found
      · rename_i fixed repaired
        exact ih _ _ _ found (cow first row phase repaired)
      · split at found
        · rename_i fixed grown
          exact ih _ _ _ found (stack first row phase grown)
        · exact Option.some.inj found ▸ first

private theorem restarting_trap (tid : Tid) (tsc : BitVec 64) (fault : Bool) (fuel : Nat)
    (s u : KernelState) (fail : Option Nat) (bits : List Bool) (trap : Trap)
    (found : Attempt.runRestarting P tid tsc fault fail (fun _ _ => {}) fuel bits s = .trap trap u) :
    ∃ t, u.external.task? tid = some t ∧ t.phase = .trapped trap := by
  induction fuel generalizing s fail bits with
  | zero => rw [Attempt.runRestarting] at found; cases found
  | succ fuel ih =>
    rw [Attempt.runRestarting] at found
    split at found <;> try contradiction
    split at found <;> try contradiction
    rename_i after executed
    cases k : Attempt.classify tid after with
    | trap held stopped =>
      obtain ⟨same,row⟩ := classified_trap k
      subst stopped
      rw [k] at found
      dsimp only at found
      split at found
      · exact ih _ _ _ found
      · split at found
        · exact ih _ _ _ found
        · cases found
          exact row
    | _ => simp [k] at found

/-- An unrepaired trap leaves the selected task in its trapped phase. -/
theorem attempt_trap_phase {s u : KernelState} {tid : Tid} {trap : Trap} (i : StepInputs)
    (task : KernelData.UserExecution s.external tid)
    (ran : Attempt.run P s task i = .trap trap u) :
    ∃ t, u.external.task? tid = some t ∧ t.phase = .trapped trap := by
  unfold Attempt.run at ran
  split at ran
  · cases ran
  · exact restarting_trap _ _ _ _ _ _ _ _ _ ran

/-- A kernel predicate across one whole instruction attempt of the selected task. -/
theorem attempt_invariant (Q : KernelData → Prop) (tid : Tid)
    (generated : Files.GeneratedStepRelation (fun k u => Q k → Q u))
    (cow : ∀ {k u trap} {t : Task}, Q k → k.task? tid = some t → t.phase = .trapped trap →
      Attempt.repairWrite? k tid trap = some u → Q u)
    (stack : ∀ {k u trap fails} {t : Task}, Q k → k.task? tid = some t → t.phase = .trapped trap →
      Attempt.growStack? k tid trap fails = some u → Q u)
    {s u : KernelState} (i : StepInputs) (task : KernelData.UserExecution s.external tid)
    (found : Attempt.run P s task i = .completed u ∨ Attempt.run P s task i = .syscall u ∨
      ∃ trap, Attempt.run P s task i = .trap trap u)
    (start : Q s.external) : Q u.external := by
  have done_ : attemptedState (Attempt.run P s task i) = some u := by
    rcases found with h | h | ⟨trap,h⟩ <;> simp [h,attemptedState]
  unfold Attempt.run at done_
  split at done_ <;> try contradiction
  exact restarting_invariant Q tid generated cow stack _ _ _ _ _ _ _ done_ start

/-- One accepted instruction attempt keeps the process field and the selected task. -/
theorem Facts.attempt (platform : Files.GeneratedPlatformFrame) {s u : KernelState} {tid child}
    (i : StepInputs) (task : KernelData.UserExecution s.external tid)
    (found : Attempt.run P s task i = .completed u ∨ Attempt.run P s task i = .syscall u ∨
      ∃ trap, Attempt.run P s task i = .trap trap u)
    (old : Facts s.external child) :
    Facts u.external child ∧ u.external.current = s.external.current := by
  refine attempt_invariant (fun k => Facts k child ∧ k.current = s.external.current) tid
    ?_ ?_ ?_ i task found ⟨old,rfl⟩
  · rintro a b tsc fault step ⟨facts,cur⟩
    have ext := platform a b tsc fault step
    exact ⟨facts.generated ext,(generated_current ext).trans cur⟩
  · rintro k v trap t ⟨facts,cur⟩ row phase ran
    obtain ⟨next,same⟩ := facts.repair_write row phase ran
    exact ⟨next,same.trans cur⟩
  · rintro k v trap fails t ⟨facts,cur⟩ row phase ran
    obtain ⟨next,same⟩ := facts.grow_stack row phase ran
    exact ⟨next,same.trans cur⟩

/-- An accepted run decision keeps the process field. The one exception is an unrepaired
trap, returned with the field at the state its kernel handler starts from. The PID-1 fork
entry consumes the program-position input `forkEntry`. -/
theorem run_step_or_trapped (platform : Files.GeneratedPlatformFrame) {s u : KernelState}
    {i : StepInputs} {es : List Event} {child : Option Tid} (old : Facts s.external child)
    (forkEntry : ∀ (task : KernelData.UserExecution s.external pid1) (after : KernelState),
      Attempt.run P s task i = .syscall after →
      Engine.syscallNumber (Machine.ThreadContext.capture after) = 57 →
      (∃ t, u.external.task? pid1 = some t ∧
        t.phase = .syscall ⟨Machine.ThreadContext.capture after⟩) → ProcessDomain s.external none)
    (step : Engine.step P s (.run i) = .next u es) :
    Facts u.external child ∨
      ∃ (tid : Tid) (task : KernelData.UserExecution s.external tid) (after : KernelState) (trap : Trap)
        (ref : KernelData.TaskAt after.external tid),
        Attempt.run P s task i = .trap trap after ∧ Facts after.external child ∧
        after.external.current = some tid ∧
        Engine.trapped P after ref trap i.failingFrameGrowths = .next u es := by
  cases curr : s.external.current with
  | none => simp [Engine.step,curr] at step
  | some tid =>
    simp only [Engine.step,curr,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false] at step
    cases user : s.external.userExecution? tid with
    | none => rw [user] at step; contradiction
    | some task =>
      simp only [user] at step
      cases attempt : Attempt.run P s task i with
      | completed next =>
        rw [attempt] at step; cases step
        exact .inl (Facts.attempt platform i task (.inl attempt) old).1
      | syscall next =>
        simp only [attempt] at step
        cases callerFound : next.external.userExecution? tid with
        | none => rw [callerFound] at step; contradiction
        | some caller =>
          rw [callerFound] at step; cases step
          left
          obtain ⟨facts,cur⟩ := Facts.attempt platform i task (.inr (.inl attempt)) old
          have selected : next.external.current = some tid := cur.trans curr
          have row : next.external.task? tid = some caller.task := Option.get_mem caller.present
          have userPhase : caller.task.phase = .user := user_of_isUser caller.user
          refine syscall_issue_facts facts selected row userPhase _ ?_
          intro parent number
          subst parent
          have entered : (next.external.setTask pid1 {caller.task with
              phase := .syscall ⟨Machine.ThreadContext.capture next⟩}).task? pid1 =
              some {caller.task with phase := .syscall ⟨Machine.ThreadContext.capture next⟩} := by
            rw [task?_setTask]
            exact if_pos rfl
          have alone : Facts s.external none :=
            ⟨forkEntry task next attempt number ⟨_,entered,rfl⟩,old.tasks,old.groups,old.fork,old.parents,
              old.leaders,old.noNotification,old.initParent.of_processes rfl, old.waits.of_tasks rfl⟩
          exact (Facts.attempt platform i task (.inr (.inl attempt)) alone).1.domain
      | trap fault next =>
        simp only [attempt] at step
        cases reached : next.external.taskAt? tid with
        | none => rw [reached] at step; contradiction
        | some ref =>
          rw [reached] at step
          obtain ⟨facts,cur⟩ := Facts.attempt platform i task (.inr (.inr ⟨_,attempt⟩)) old
          exact .inr ⟨tid,task,next,fault,ref,attempt,facts,cur.trans curr,step⟩
      | reject | gap => rw [attempt] at step; contradiction

end ProvableZdr.Gate.Proof.Procs
