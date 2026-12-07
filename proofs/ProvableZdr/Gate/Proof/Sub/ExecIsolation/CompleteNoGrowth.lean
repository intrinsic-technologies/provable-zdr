import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecNoGrowth

/-! # `CompleteNoGrowth`: the commit of the setup child's `execve` never grows a stack

Used inside the induction (`Machine/Extra/ChildPathProgress.lean`): no
`Machine.Invariant`, `Invariant.sourceFacts` or `Row.holds` in this file or its imports.

Why a walk: `Execve.complete` is kernel code (exit stages and the image install), not a catalog
handler, so no `catalogHandlerFrames` row covers it. The walk goes over its stages from the
kernel the reply hands it. -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation.CompleteNoGrowthProof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk Execs
open Extra Extra.ChildTrack KernelFrame
open Sub.ChildExecPath ExecNoGrowthProof

/-! ## Releasing resources never stops for a growth

The release functions return `Except Stop`, and every stop they raise is a gap or an invariant
(their `Except String` steps go through `mapError Stop.gap`), so none is a growth. This holds from
any kernel. -/

/-- `x` is not a stop for a stack growth. -/
def Calm {α : Type} (x : Except Stop α) : Prop :=
  ∀ sp a n r, x ≠ .error (.input (.grewStack sp a n r))

namespace Calm

theorem ok {α : Type} (v : α) : Calm (.ok v : Except Stop α) := fun _ _ _ _ h => by cases h

theorem ret {α : Type} (v : α) : Calm (pure v : Except Stop α) := fun _ _ _ _ h => by cases h

theorem gap {α : Type} (msg : String) : Calm (throw (.gap msg) : Except Stop α) :=
  fun _ _ _ _ h => by cases h

theorem invariant {α : Type} (msg : String) : Calm (throw (.invariant msg) : Except Stop α) :=
  fun _ _ _ _ h => by cases h

theorem bind {α β : Type} {x : Except Stop α} {f : α → Except Stop β} (first : Calm x)
    (rest : ∀ a, Calm (f a)) : Calm (x >>= f) := by
  intro sp a n r h
  cases hx : x with
  | error e =>
    rw [hx] at h
    change Except.error e = _ at h
    exact first sp a n r (hx.trans (congrArg Except.error (Except.error.inj h)))
  | ok v =>
    rw [hx] at h
    change f v = _ at h
    exact rest v sp a n r h

theorem mapError {α : Type} (x : Except String α) : Calm (x.mapError Stop.gap) := by
  intro sp a n r h
  cases x <;> simp [Except.mapError] at h

theorem loop {α β : Type} (items : List α) (init : β) (f : α → β → Except Stop (ForInStep β))
    (step : ∀ i b, Calm (f i b)) : Calm (forIn items init f) := by
  induction items generalizing init with
  | nil => exact ret _
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine bind (step x init) (fun s => ?_)
    cases s with
    | done b => exact ret _
    | yield b => exact ih b

theorem range {β : Type} (r : Std.Legacy.Range) (init : β) (f : Nat → β → Except Stop (ForInStep β))
    (step : ∀ i b, Calm (f i b)) : Calm (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop _ _ _ step

end Calm

local macro "calm_step" : tactic => `(tactic| first
  | with_reducible exact Calm.ret _
  | with_reducible exact Calm.ok _
  | with_reducible exact Calm.gap _
  | with_reducible exact Calm.invariant _
  | with_reducible exact Calm.mapError _
  | with_reducible refine Calm.bind ?_ (fun _ => ?_)
  | with_reducible refine Calm.loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine Calm.range _ _ _ (fun _ _ => ?_)
  | split
  | dsimp only)

/-! ## The quiet steps of the commit -/

local macro "quiet_step" : tactic => `(tactic| (try dsimp only) <;> first
  | exact Files.NoGrowth.answer
  | exact Files.NoGrowth.get
  | apply Files.NoGrowth.pure
  | exact quiet_throw _ (fun _ _ _ _ h => by cases h)
  | exact quiet_set _
  | exact quiet_modify _
  | exact quiet_liftRequire _
  | apply Files.NoGrowth.branch
  | refine Files.NoGrowth.dependent (fun _ => ?_) (fun _ => ?_)
  | refine Files.NoGrowth.bind ?_ (fun _ => ?_)
  | (split))

theorem quiet_fileTable : Files.NoGrowth getFileTable := by
  unfold getFileTable; repeat' quiet_step

/-- A lifted release (`mapError Stop.gap`) stops with a gap, never a growth. -/
theorem quiet_liftGap {α : Type} (x : Except String α) :
    Files.NoGrowth (liftM (x.mapError Stop.gap) : SysM α) := by
  intro c sp a n r h
  cases x with
  | error e => cases h
  | ok v => cases h

/-- Installing the released kernel and its vsock closes never stops. -/
theorem quiet_setReleased (kernel : KernelData) : Files.NoGrowth (setReleased kernel) := by
  intro c sp a n r h
  rw [setReleased_run] at h
  cases h

/-- Adapted from `PrefixExitExec.commitGroup_no_grew` (private there). -/
theorem commitGroup_calm {pid : ProcessId} {status : ExitStatus} {ctx : Context}
    {sp start count rem : Nat} :
    ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx ≠
      .error (.input (.grewStack sp start count rem)) := by
  intro h
  revert h
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.commitGroup))))
  intro h
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at h
  cases hp : ctx.kernel.process? pid with
  | none => rw [hp] at h; cases h
  | some group =>
    rw [hp] at h; dsimp only at h
    unfold setKernel at h
    simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind] at h
    cases h

/-- A loader failure after the commit only queues the group's exit when PID 1, of another
process, is still present: `Exit.fatal` runs no stage, so nothing grows. Adapted from the growth
half of `PrefixExitExec.execveFatal_peer`, which reads PID 1's task from `Files.DeliveryReady`. -/
theorem fatal_calm {file : FileId} {c : Context} {tid : Tid} {task init : Task}
    (cur : c.kernel.current = some tid) (found : c.kernel.task? tid = some task)
    (initFound : c.kernel.task? pid1 = some init) (apart : init.process ≠ task.process)
    {sp start count rem : Nat} :
    ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run c ≠
      .error (.input (.grewStack sp start count rem)) := by
  intro ran
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.fatal))))
  intro ran
  rcases KWalk.run_bind_error ran with h1 | ⟨running, c1, r1, ran⟩
  · exact quiet_task _ _ _ _ _ h1
  obtain ⟨eq1, cur1⟩ := run_getCurrentTask r1; rw [eq1] at ran
  obtain rfl : task = running := by simpa [KernelData.currentTask?, cur, found] using cur1
  rcases KWalk.run_bind_error ran with h2 | ⟨_, c2, r2, ran⟩
  · simp only [StateT.run_modify] at h2; cases h2
  cases r2
  rcases KWalk.run_bind_error ran with h3 | ⟨_, c3, r3, ran⟩
  · unfold modifyKernel setKernel at h3
    simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, pure_bind] at h3; cases h3
  cases r3
  unfold Exit.fatal at ran
  rw [StateT.run_bind, StateT.run_get, pure_bind] at ran
  try dsimp only at ran
  rcases KWalk.run_bind_error ran with h4 | ⟨_, c4, rc, ran⟩
  · rw [Files.check_init_exit_eq] at h4
    cases hreq : task.process.requireNotGlobalInit
        (c.kernel.clearUnkillable task.process).hostFacts.nestedPidNamespace with
    | error f =>
      simp only [hreq, liftRequire] at h4
      dsimp only [throw, throwThe, MonadExceptOf.throw, StateT.run] at h4
      unfold MissingFact.stop at h4; split at h4 <;> cases h4
    | ok _ => simp only [hreq, liftRequire] at h4; cases h4
  rcases KWalk.run_bind_error ran with h5 | ⟨members, mid, rcom, ran⟩
  · exact commitGroup_calm h5
  have initKept : (c.kernel.clearUnkillable task.process).task? pid1 = some init := by
    unfold KernelData.clearUnkillable; split <;> exact initFound
  have hfast : (members.length == mid.kernel.tasks.size) = false := by
    have heqC : c4 = Context.mk (c.kernel.clearUnkillable task.process) c.answers
        (c.events ++ [Event.execLoaderDeath task.process file]) c.failedGrowths c.cpu := by
      cases hreq : task.process.requireNotGlobalInit
          (c.kernel.clearUnkillable task.process).hostFacts.nestedPidNamespace with
      | error f =>
        rw [Files.check_init_exit_eq] at rc; simp only [hreq, liftRequire] at rc
        dsimp only [throw, throwThe, MonadExceptOf.throw, StateT.run] at rc; cases rc
      | ok _ =>
        rw [Files.check_init_exit_eq] at rc; simp only [hreq, liftRequire] at rc
        exact (Prod.mk.inj (Except.ok.inj rc)).2.symm
    rw [heqC] at rcom
    have ⟨hmem, _⟩ := Departs.commitGroup rcom
    rw [hmem, ChildKept.commit_count rcom]
    exact beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (ChildKept.fewer_threads initKept apart))
  rw [StateT.run_bind, StateT.run_get, pure_bind] at ran; try dsimp only at ran
  rcases KWalk.run_bind_error ran with hmod | ⟨_, _, rmod, ran⟩
  · unfold modifyKernel at hmod; simp only [StateT.run_modify] at hmod; cases hmod
  cases rmod
  simp only [hfast, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ran
  cases ran

/-- With no robust list and no other task on its address space, the exit cleanup of the
exec caller writes nothing. Adapted from `CrossTask.child_cleanup_run` and
`Extra.KernelStop.separate_mm`, with the address-space separation as an argument. -/
theorem cleanup_noop {tid : Tid} {T : Task} {k : KernelData} (c : Context)
    (robust : T.robustHead = 0)
    (alone : ∀ id t, k.task? id = some t → id ≠ tid → t.space ≠ T.space) :
    (Exit.cleanup tid T (Exit.mmShared k tid T)).run c = .ok ((), c) := by
  have shared : Exit.mmShared k tid T = false := by
    unfold Exit.mmShared
    apply List.any_eq_false.mpr
    rintro ⟨id, t⟩ member
    by_cases same : id = tid
    · simp [same]
    · have row : k.task? id = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
      simp [alone id t row same]
  rw [shared]
  simp [Exit.cleanup, Exit.robustCleanup, robust, StateT.run_bind, StateT.run_pure]
  <;> rfl

/-- A kernel whose task table replaces `tid`'s entry. -/
theorem task_replaced {g k : KernelData} {tid : Tid} {v : Task}
    (eq : g.tasks = (k.tasks.erase tid).insert tid v) (x : Tid) :
    g.task? x = if tid = x then some v else k.task? x := by
  simp only [KernelData.task?, eq, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
    Std.TreeMap.getElem?_erase, LinuxUserProofs.tid_compare_eq]
  split <;> rfl

theorem setTask_other {k : KernelData} {tid x : Tid} {v : Task} (ne : tid ≠ x) :
    (k.setTask tid v).task? x = k.task? x := by
  simp only [ne, ↓reduceIte, KernelData.task?, KernelData.setTask, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_insert, LinuxUserProofs.tid_compare_eq]

/-! ## The claim -/

/-- `CompleteNoGrowth`: from the source kernel with the caller's rseq refresh requested, the
commit of the setup child's `execve` never stops for a stack growth. -/
theorem completeNoGrowth : ExecNoGrowthProof.CompleteNoGrowth := by
  intro h s tid call src other pending nr work c sp a n r at0 ran
  have mi := src.machine
  have pk : PrefixData s.external := src.extra.prefixData mi
  obtain ⟨current, found, _⟩ := pendingSyscall_lookup call
  obtain ⟨_, leader, only, init, initFound, _, _, apart⟩ := ExecReplyPathProof.child_start mi call nr
  have robust : call.task.robustHead = 0 := (src.extra.stop.exitWork _ _ found).1
  have childSpace : call.task.space ≠ ⟨0⟩ := pk.peer_space_ne_zero other found
  have initSpace : init.space = ⟨0⟩ := pk.bssValid.pid1Space init initFound
  have hcur : c.kernel.current = some tid := by rw [at0]; exact current
  have hlook : ∀ x, c.kernel.task? x = if tid = x then some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task))
      else s.external.task? x := by
    intro x
    rw [at0]
    by_cases same : tid = x
    · subst same; simp [task?_setTask]
    · simp only [same, ↓reduceIte, KernelData.task?, KernelData.setTask, Std.TreeMap.get?_eq_getElem?,
        Std.TreeMap.getElem?_insert, LinuxUserProofs.tid_compare_eq]
  have hfound : c.kernel.task? tid = some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task)) := by
    rw [hlook]; simp
  have hleader : (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task)).process.leaderTid = tid := leader
  unfold Execve.complete at ran
  rcases KWalk.run_bind_error ran with h1 | ⟨caller, c1, r1, ran⟩
  · exact quiet_current _ _ _ _ _ h1
  obtain ⟨eq1, sel1⟩ := run_getCurrent r1; rw [eq1] at ran
  obtain rfl : tid = caller := Option.some.inj (hcur.symm.trans sel1)
  rcases KWalk.run_bind_error ran with h2 | ⟨running, c2, r2, ran⟩
  · exact quiet_task _ _ _ _ _ h2
  obtain ⟨eq2, cur2⟩ := run_getCurrentTask r2; rw [eq2] at ran
  obtain rfl : Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task) = running := by
    simpa [KernelData.currentTask?, hcur, hfound] using cur2
  rw [StateT.run_bind, StateT.run_get, pure_bind] at ran
  dsimp only at ran
  split at ran
  · rcases KWalk.run_bind_error ran with hu | ⟨_, _, hu, _⟩ <;> cases hu
  simp only [hleader, beq_self_eq_true, ↓reduceIte] at ran
  rcases KWalk.run_bind_error ran with hset | ⟨_, c3, rset, ran⟩
  · unfold setKernel at hset; simp only [StateT.run_modify] at hset; cases hset
  cases rset
  have replaced : ∀ (g : KernelData), g.tasks = ((c.kernel.modifyProcess call.task.process
      (fun p => { p with exitedLeader := none, signalTarget := none })).tasks.erase tid).insert tid
      { Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task) with threadOrder := 0 } → ∀ x,
      g.task? x = if tid = x then some { Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task) with threadOrder := 0 }
        else c.kernel.task? x :=
    fun g eq x => task_replaced eq x
  have alone : ∀ (g : KernelData), g.tasks = ((c.kernel.modifyProcess call.task.process
      (fun p => { p with exitedLeader := none, signalTarget := none })).tasks.erase tid).insert tid
      { Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task) with threadOrder := 0 } →
      ∀ id t, g.task? id = some t → id ≠ tid → t.space ≠ (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task)).space := by
    intro g eq id t got ne
    rw [replaced g eq id, if_neg (fun e => ne e.symm), hlook, if_neg (fun e => ne e.symm)] at got
    rcases only id t got with mine | isInit
    · exact (ne mine).elim
    · subst isInit
      obtain rfl : init = t := Option.some.inj (initFound.symm.trans got)
      rw [initSpace]
      exact fun e => childSpace e.symm
  have robust' : (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task)).robustHead = 0 := robust
  rcases KWalk.run_bind_error ran with hcl | ⟨_, c4, rcl, ran⟩
  · rw [cleanup_noop _ robust' (alone _ ?_)] at hcl
    · cases hcl
    · rfl
  rw [cleanup_noop _ robust' (alone _ ?_)] at rcl
  rotate_left
  · rfl
  cases rcl
  rcases KWalk.run_bind_error ran with hmod | ⟨_, c5, rmod, ran⟩
  · exact quiet_modifyCurrentTask _ _ _ _ _ _ hmod
  obtain ⟨tid5, t5, cur5, found5, k5⟩ := run_modifyCurrentTask rmod
  obtain rfl : tid = tid5 := Option.some.inj cur5
  rw [replaced _ ?_ tid, if_pos rfl] at found5
  rotate_left
  · rfl
  obtain rfl : { Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task) with threadOrder := 0 } = t5 := Option.some.inj found5
  have cur6 : c5.kernel.current = some tid := by rw [k5]; rfl
  have found6 : c5.kernel.task? tid = some
      (Rseq.clear { Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task) with threadOrder := 0, robustHead := 0, clearChildTid := 0 }) := by
    rw [k5, task?_setTask]; simp
  have init6 : c5.kernel.task? pid1 = some init := by
    rw [k5, setTask_other other, replaced _ ?_ pid1, if_neg other, hlook, if_neg other]
    · exact initFound
    · rfl
  have apart6 : init.process ≠ (Rseq.clear { Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task) with
      threadOrder := 0, robustHead := 0, clearChildTid := 0 }).process := apart
  cases work with
  | killed file _ => exact fatal_calm cur6 found6 init6 apart6 ran
  | install file exe input choice layout stackLimit interpreter =>
    dsimp only at ran
    rcases KWalk.run_bind_error ran with h6 | ⟨failed, c6, rfail, ran⟩
    · exact quiet_allocationFailed _ _ _ _ _ _ h6
    have same6 := Execs.reads_allocationFailed .ENOMEM rfail
    cases failed with
    | true =>
      simp only [↓reduceIte] at ran
      exact fatal_calm (by rw [same6]; exact cur6) (by rw [same6]; exact found6)
        (by rw [same6]; exact init6) apart6 ran
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ran
      refine (?_ : Files.NoGrowth _) _ _ _ _ _ ran
      repeat' first
        | exact quiet_fileTable
        | exact quiet_getProcess
        | exact quiet_task
        | exact quiet_liftGap _
        | exact quiet_setReleased _
        | quiet_step

/-- `ExecNoGrowth`, closed. -/
theorem execNoGrowth : ExecReplyPathProof.ExecNoGrowth := execNoGrowth_of completeNoGrowth

end ProvableZdr.Gate.Proof.Sub.ExecIsolation.CompleteNoGrowthProof
