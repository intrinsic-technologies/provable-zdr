import ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable.Rows
import ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable.Calls
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReleaseWalk
import ProvableZdr.Gate.Proof.Machine.Quiet.ExitCleanupFrame
import ProvableZdr.Gate.Proof.Files.GroupExit

/-! # The exit code across `Kept`

The kernel updates of `Exit.fatal`, `Exit.group` and the exit stages, for a group other than
PID 1's: the threads of that group start their exit (`beginThread`), the departing task's
resources are released (`releaseDeparted`, on a descriptor table other than `T`), its row goes,
its children are reparented and its parent is notified. The proofs follow `Receive.Pid1KeepCore`
(`Safe.commitGroup`, `reparent_keep`, `SafeOutcome.exitAdvance`, `Safe.exitRunStages`), with the
frame `Kept T G` in place of `Pid1Keep`. -/

namespace ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Files
open ProvableZdr.Gate.Proof

variable {T : FileTableId} {G : ProcessId}

namespace Kept

/-- A change of another task's row that keeps its table and group. -/
theorem modifyTask_other {k : KernelData} {tid : Tid} (ne : tid ≠ pid1) (f : Task → Task)
    (table : ∀ t, (f t).fileTable = t.fileTable) (group : ∀ t, (f t).process = t.process) :
    Kept T G k (k.modifyTask tid f) := by
  intro ap
  refine ⟨⟨ap.away, ?_, ?_, ap.held⟩, rfl, ?_⟩
  · intro t got
    rw [task?_modifyTask] at got
    split at got
    · rename_i eq; exact absurd eq ne
    · exact ap.init t got
  · intro other t nid got
    rw [task?_modifyTask] at got
    split at got
    · rename_i eq
      subst eq
      obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp got
      rw [table, group]
      exact ap.others _ old nid was
    · exact ap.others other t nid got
  · intro h
    rw [task?_modifyTask]
    split
    · rename_i eq; exact absurd eq ne
    · exact h

/-- The row of another task goes, and no task is selected. -/
theorem depart {k u : KernelData} {tid : Tid} (ne : tid ≠ pid1)
    (tasks : u.tasks = k.tasks.erase tid) (tables : u.fileTables = k.fileTables)
    (current : u.current = none) : Kept T G k u := by
  have look : ∀ id, id ≠ tid → u.task? id = k.task? id := by
    intro id nid
    simp only [KernelData.task?, tasks, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase]
    rw [ite_eq_right_iff.mpr (fun eq => (nid ((tid_compare_eq _ _).mp eq).symm).elim)]
  have gone : u.task? tid = none := by
    simp only [KernelData.task?, tasks, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase]
    rw [if_pos ((tid_compare_eq _ _).mpr rfl)]
  have tabs : ∀ id, u.fileTable? id = k.fileTable? id := by
    intro id; simp only [KernelData.fileTable?, tables]
  intro ap
  refine ⟨⟨by rw [current]; exact nofun, ?_, ?_, ?_⟩, tabs T, ?_⟩
  · intro t got
    rw [look pid1 (Ne.symm ne)] at got
    exact ap.init t got
  · intro other t nid got
    by_cases same : other = tid
    · subst same; rw [gone] at got; cases got
    · rw [look other same] at got
      exact ap.others other t nid got
  · rw [tabs]; exact ap.held
  · intro h; rw [look pid1 (Ne.symm ne)]; exact h

open scoped LinuxUserProofs.VM.FileTableOrder in
/-- A descriptor table other than `T` goes. -/
theorem eraseTable {k u : KernelData} {id : FileTableId} (ne : id ≠ T)
    (tables : u.fileTables = k.fileTables.erase id) (tasks : u.tasks = k.tasks)
    (current : u.current = k.current) : Kept T G k u := by
  have lookup : u.fileTable? T = if compare id T = .eq then none else k.fileTable? T := by
    simp only [KernelData.fileTable?, tables, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_erase]
  have look : u.fileTable? T = k.fileTable? T := by
    rw [lookup, ite_eq_right_iff.mpr (fun eq => (ne (Std.LawfulEqCmp.eq_of_compare eq)).elim)]
  have rows : ∀ t, u.task? t = k.task? t := by intro t; simp only [KernelData.task?, tasks]
  intro ap
  refine ⟨⟨by rw [current]; exact ap.away, fun t got => ap.init t (by rw [← rows]; exact got),
    fun other t nid got => ap.others other t nid (by rw [← rows]; exact got), look ▸ ap.held⟩,
    look, fun h => by rw [rows]; exact h⟩

theorem modifyProcess (k : KernelData) (pid : ProcessId) (f : Process → Process) :
    Kept T G k (k.modifyProcess pid f) := of_same .of_fields

/-- A task with exit work is selected: it is not PID 1. -/
theorem select_working {k : KernelData} {tid : Tid} {w : Task.ExitWork}
    (working : (k.task? tid).bind Task.exitWork = some w) :
    Kept T G k { k with current := some tid } := by
  intro ap
  have ne : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨t, row, stage⟩ := Option.bind_eq_some_iff.mp working
    rw [(ap.init t row).2.2] at stage
    cases stage
  exact select k ne ap

/-- An exiting thread of another group. -/
theorem beginThread {k : KernelData} {tid : Tid} (ne : tid ≠ pid1) (t : Task) (status : ExitStatus)
    (pf : Bool) : Kept T G k (Exit.beginThread k tid t status pf) := by
  unfold Exit.beginThread
  dsimp only [Id.run, bind, pure]
  split
  · exact refl _
  · have first : Kept T G k (k.retargetSignals tid t (~~~t.blockedSignals)) :=
      of_edits (Edits.retargetSignals _ _ _ _)
    split <;> split <;>
      first
      | exact first.trans (modifyTask_other ne _ (fun _ => rfl) (fun _ => rfl))
      | (refine Kept.trans ?_ (modifyProcess _ _ _)
         exact first.trans (modifyTask_other ne _ (fun _ => rfl) (fun _ => rfl)))

/-- The threads of another group start their exit. -/
theorem beginThreads (k : KernelData) (status : ExitStatus) (xs : List (Tid × Task))
    (others : ∀ p ∈ xs, p.1 ≠ pid1) :
    Kept T G k (xs.foldl (fun cur p => Exit.beginThread cur p.1 p.2 status false) k) := by
  induction xs generalizing k with
  | nil => exact refl _
  | cons p tail ih =>
    exact (beginThread (others p List.mem_cons_self) p.2 status false).trans
      (ih _ (fun q mem => others q (List.mem_cons_of_mem _ mem)))

/-- The members of a group other than PID 1's are not PID 1. -/
theorem members_other {k : KernelData} (ap : Apart T G k) {pid : ProcessId} (ne : pid ≠ G) :
    ∀ p ∈ k.threadsInOrder pid, p.1 ≠ pid1 := by
  intro p mem eq
  unfold KernelData.threadsInOrder at mem
  rw [List.mem_mergeSort, List.mem_filter] at mem
  have lookup : k.task? p.1 = some p.2 := by
    simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
      Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem.1
  have grouped : p.2.process = pid := beq_iff_eq.mp mem.2
  rw [eq] at lookup
  exact ne (grouped.symm.trans (ap.init p.2 lookup).2.1)

/-- Releasing the resources of a departing task whose descriptor table is not `T`. -/
theorem releaseDeparted {k u : KernelData} {task : Task} {es : List Event} (ne : task.fileTable ≠ T)
    (ran : k.releaseDepartedE [task] = .ok (u, es)) : Kept T G k u := by
  refine KernelFrame.release_table_fold (A := Kept T G k) (B := Kept T G k) ?_ ?_ (refl k) ?_ ran
  · refine ⟨fun h f => h.trans (table_other ne f), ?_⟩
    rintro m fd h ⟨v, es'⟩ ok
    exact h.trans (of_same (Same.releaseOpenFileChecked ok))
  · refine ⟨?_, ?_, ?_⟩
    · rintro m fd h ⟨v, es'⟩ ok
      exact h.trans (of_same (Same.releaseOpenFileChecked ok))
    · rintro m fd h ⟨v, es'⟩ ok
      exact h.trans (of_same (Same.releaseOpenFile ok))
    · rintro m h time last (rfl | rfl)
      · exact h.trans (of_same .of_fields)
      · refine h.trans (of_same (Same.of_fields ?_ ?_ ?_)) <;>
        (run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
          (Lean.mkPrivateNameCore `LinuxUser.ProcessExit `LinuxUser.KernelData.retainBacking))))) <;> rfl
  · intro g h sp ft fs _ ftEq _ _
    refine h.trans ?_
    rcases ftEq with rfl | ⟨rfl, _⟩
    · exact of_same .of_fields
    · exact eraseTable ne rfl rfl rfl

end Kept

/-! ## Robust-list and child-TID cleanup -/

instance (origin : KernelData) : Quiet.ExitCleanup.Operations (Kept T G origin) where
  stores old e := old.trans (.of_same (.of_stores e))
  wake tid old := old.trans (.of_edits (Edits.wakeWaiter _ tid))

theorem From.cleanup {origin : KernelData} (tid : Tid) (task : Task) (shared : Bool) :
    Walk.From (Kept T G) origin (Exit.cleanup tid task shared) :=
  From.of_keeps (Quiet.ExitCleanup.cleanup tid task shared)

/-! ## Committing a group exit -/

theorem From.commitGroup {origin : KernelData} {pid : ProcessId} (ne : pid ≠ G)
    (status : ExitStatus) :
    Walk.From (Kept T G) origin
      ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status) := by
  intro ctx last members prior ran
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  cases hp : ctx.kernel.process? pid with
  | none => rw [hp] at ran; cases ran
  | some group =>
    rw [hp] at ran; cases ran
    refine prior.trans fun now => ?_
    refine (((Kept.of_same .of_fields).trans (Kept.of_same .of_fields)).trans
      (Kept.beginThreads _ _ _ (Kept.members_other now ne))) now

/-! ## Reparenting, notification and the exit stages -/

namespace Kept

theorem reparentChildren (k : KernelData) (children : List ProcessId) (parent : Option Tid)
    (ext : ExternalParent := .unknown) : Kept T G k (k.reparentChildren children parent ext) := by
  unfold KernelData.reparentChildren
  apply List.foldlRecOn (motive := Kept T G k) _ _ (refl k)
  intro u prev pid _
  exact prev.trans (modifyProcess _ _ _)

theorem modifyTask_uncurrent {k : KernelData} {tid : Tid} (ne : tid ≠ pid1) (f : Task → Task)
    (table : ∀ t, (f t).fileTable = t.fileTable := by exact fun _ => rfl)
    (group : ∀ t, (f t).process = t.process := by exact fun _ => rfl) :
    Kept T G k { k.modifyTask tid f with current := none } :=
  (modifyTask_other ne f table group).trans (uncurrent _)

theorem prepared {k u : KernelData} {pid : ProcessId} {queue : Bool}
    (ran : k.prepareParentNotification pid = .ok (u, queue)) : Kept T G k u :=
  of_edits (Edits.prepared ran)

theorem queued {k u : KernelData} {pid : ProcessId} {allocated : Bool}
    {answers rest : List Syscalls.Answer}
    (ran : k.queueParentNotification pid allocated answers = some (u, rest)) : Kept T G k u :=
  of_edits (Edits.queued ran)

theorem retireSignalTarget (k : KernelData) (pid : ProcessId) (tid : Tid) :
    Kept T G k (k.retireSignalTarget pid tid) := by
  unfold KernelData.retireSignalTarget
  dsimp only [Id.run, pure, bind]
  repeat' first | exact refl _ | exact modifyProcess _ _ _ | split

theorem rememberLeader (k : KernelData) (pid : ProcessId) :
    Kept T G k (k.rememberLeader pid) := by
  unfold KernelData.rememberLeader
  dsimp only [Id.run, pure, bind]
  repeat' first | exact refl _ | exact modifyProcess _ _ _ | split

end Kept

/-- The kernel `reparent` returns, from a departing task outside namespace init (a copy of
`Receive.reparent_keep` at `Kept T G`). -/
theorem reparent_kept {k : KernelData} {tid : Tid} {task : Task} {ctx last : Context} {out : KernelData}
    (otherPid : task.process ≠ .namespaceInit)
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.reparent) k tid task).run ctx = .ok (out, last)) :
    Kept T G k out := by
  have passOver (k0 : KernelData) (xs : List ProcessId) : ∀ {c l o},
      ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.passOverAncestors) k0 xs).run c = .ok (o, l) →
      Kept T G k0 o := by
    intro c l o hr
    revert hr
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.passOverAncestors))))
    intro hr
    dsimp only at hr
    obtain ⟨o1, c1, hloop, hret⟩ := run_bind_ok hr
    cases hret
    have step (ys : List ProcessId) (acc : KernelData) {c' l' o'}
        (h : (forIn (m := SysM) ys acc fun ancestor __s =>
          have kernel := __s
          if (kernel.aliveThread? ancestor).isSome = true then
            match (kernel.process? ancestor).bind fun x => x.childSubreaper.toOption with
            | some true => do
              throw (Stop.input ReplyError.invalid)
              pure (ForInStep.yield kernel)
            | some false => pure (ForInStep.yield kernel)
            | none =>
              have kernel := kernel.modifyProcess ancestor fun p => { p with childSubreaper := .known false }
              pure (ForInStep.yield kernel)
          else pure (ForInStep.yield kernel)).run c' = Except.ok (o', l')) : Kept T G acc o' := by
      induction ys generalizing acc c' with
      | nil => rw [List.forIn_nil] at h; cases h; exact .refl _
      | cons a rest ih =>
        rw [List.forIn_cons] at h
        obtain ⟨st, mid, h1, h2⟩ := run_bind_ok h
        dsimp only at h1
        split at h1
        · split at h1
          · cases h1
          · cases h1; exact ih acc h2
          · cases h1
            refine Kept.trans ?_ (ih _ h2)
            exact Kept.modifyProcess acc a _
        · cases h1; exact ih acc h2
    exact step xs k0 hloop
  have initAd (k0 : KernelData) : ∀ {c l o t},
      ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.initAdopter) k0).run c = .ok ((o, t), l) →
      Kept T G k0 o := by
    intro c l o t hr
    revert hr
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.initAdopter))))
    intro hr
    dsimp only at hr
    cases halive : k0.aliveThread? .namespaceInit with
    | none => rw [halive] at hr; cases hr; exact .refl _
    | some alive =>
      rw [halive] at hr; dsimp only at hr
      split at hr
      · cases hr; exact .refl _
      · cases hproc : k0.process? .namespaceInit with
        | none => rw [hproc] at hr; cases hr; exact .refl _
        | some init =>
          rw [hproc] at hr; dsimp only at hr
          cases hsub : init.childSubreaper.toOption with
          | some b =>
            rw [hsub] at hr
            cases b <;> cases hr <;> exact .refl _
          | none =>
            rw [hsub] at hr; dsimp only at hr
            obtain ⟨a, mid, r1, r2⟩ := run_bind_ok hr
            cases a <;> (cases r2; exact Kept.modifyProcess _ _ _)
  have adopt (k0 : KernelData) (ch : List ProcessId) (ad : Tid) : ∀ {c l o},
      ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.adoptChildren) k0 ch ad).run c = .ok (o, l) →
      Kept T G k0 o := by
    intro c l o hr
    revert hr
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.adoptChildren))))
    intro hr
    let k1 := k0.reparentChildren ch (some ad)
    have kk1 : Kept T G k0 k1 := Kept.reparentChildren k0 ch (some ad)
    dsimp only at hr
    cases hlist : ch.filter (fun pid => (k1.process? pid).any (fun p => p.exitStatus.isSome)) with
    | nil => rw [hlist] at hr; cases hr; exact kk1
    | cons first others =>
      rw [hlist] at hr
      obtain ⟨⟨prepared, q⟩, c0, rPrep, hr⟩ := run_bind_ok hr
      have prep : k1.prepareParentNotification first = .ok (prepared, q) := by
        cases hp : k1.prepareParentNotification first with
        | error e =>
          simp [k1, hp, Except.mapError, liftM, monadLift, MonadLift.monadLift,
            Functor.map, Except.map] at rPrep
        | ok pair =>
          simp only [k1, hp, Except.mapError, liftM, monadLift, MonadLift.monadLift] at rPrep
          cases rPrep; rfl
      have kp := kk1.trans (Kept.prepared prep)
      -- lean-x86: the queued notification is read with `readWith`.
      have readQueued {k' : KernelData} {pid alloc} {c' l' o'}
          (hq : (readWith (k'.queueParentNotification pid alloc)).run c' = .ok (o', l')) : Kept T G k' o' := by
        unfold readWith at hq
        obtain ⟨c0', m0, hget, hq⟩ := run_bind_ok hq
        cases hget
        split at hq
        · next value rest heq =>
          obtain ⟨_, m1, rm, rfin⟩ := run_bind_ok hq
          cases rm; cases rfin
          exact Kept.queued heq
        · cases hq
      have remLoop (rem : List ProcessId) (acc : KernelData) {c' l' o'}
          (hloop : (forIn (m := SysM) rem acc fun pid __s => do
            let __x ← liftM (Except.mapError Stop.gap (__s.prepareParentNotification pid))
            pure (ForInStep.yield __x.1)).run c' = Except.ok (o', l')) : Kept T G acc o' := by
        induction rem generalizing acc c' with
        | nil => rw [List.forIn_nil] at hloop; cases hloop; exact .refl _
        | cons p ps ih =>
          rw [List.forIn_cons] at hloop
          obtain ⟨st, mid, h1, h2⟩ := run_bind_ok hloop
          cases pp : acc.prepareParentNotification p with
          | error e =>
            simp only [pp, Except.mapError, liftM, monadLift, MonadLift.monadLift] at h1
            cases h1
          | ok pr =>
            simp only [pp, Except.mapError, liftM, monadLift, MonadLift.monadLift,
              StateT.run_bind, StateT.run_pure] at h1
            cases h1
            exact (Kept.prepared pp).trans (ih pr.1 h2)
      cases q with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hr
        obtain ⟨o1, _, hloop, hret⟩ := run_bind_ok hr; cases hret
        exact kp.trans (remLoop others prepared hloop)
      | true =>
        simp only [↓reduceIte] at hr
        obtain ⟨alloc, c1, _, hr⟩ := run_bind_ok hr
        split at hr
        · obtain ⟨pid, c2, _, hr1⟩ := run_bind_ok hr
          obtain ⟨queued, c3, r3, hr2⟩ := run_bind_ok hr1
          obtain ⟨o1, _, hloop, hret⟩ := run_bind_ok hr2; cases hret
          exact (kk1.trans (readQueued r3)).trans (remLoop _ queued hloop)
        · obtain ⟨pid, c2, _, hr1⟩ := run_bind_ok hr
          obtain ⟨queued, c3, r3, hr2⟩ := run_bind_ok hr1
          obtain ⟨o1, _, hloop, hret⟩ := run_bind_ok hr2; cases hret
          exact (kk1.trans (readQueued r3)).trans (remLoop _ queued hloop)
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.reparent))))
  intro ran
  have notInit : ¬((task.process == .namespaceInit && tid == k.namespaceReaper) = true) := by
    simp [otherPid]
  rw [show (if (task.process == .namespaceInit && tid == k.namespaceReaper) = true then _ else _) = _
    from ite_eq_right notInit] at ran
  dsimp only at ran
  cases hch : (k.childrenOf tid).isEmpty with
  | true => rw [hch] at ran; cases ran; exact .refl _
  | false =>
    simp only [hch, Bool.false_eq_true, ↓reduceIte] at ran
    cases hsib : k.aliveThread? task.process with
    | some id => rw [hsib] at ran; cases ran; exact Kept.reparentChildren k _ _
    | none =>
      rw [hsib] at ran; dsimp only at ran
      have hni2 : (((k.task? k.namespaceReaper).any (fun x => x.process == ProcessId.namespaceInit) &&
          task.process == ProcessId.namespaceInit) = true) → False := by
        intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact otherPid h.2
      rw [ite_eq_right hni2] at ran
      let modeledInit := (k.task? k.namespaceReaper).any (fun x => x.process == ProcessId.namespaceInit)
      let chain := k.ancestors task.process
      let beforeInit := chain.takeWhile (fun x => x != ProcessId.namespaceInit)
      let rootedAtInit := modeledInit && chain.contains ProcessId.namespaceInit
      let mayBeSubreaper (pid : ProcessId) : Bool :=
        (k.aliveThread? pid).isSome && (k.process? pid).any (fun p => p.childSubreaper.toOption != some false)
      cases h1 : rootedAtInit && !beforeInit.any mayBeSubreaper with
      | true =>
        change StateT.run (if (rootedAtInit && !beforeInit.any mayBeSubreaper) = true then _ else _) ctx = Except.ok (out, last) at ran
        simp only [h1, ↓reduceIte] at ran
        obtain ⟨⟨upd, ad⟩, c1, r1, r2⟩ := run_bind_ok ran
        exact (initAd k r1).trans (adopt upd _ ad r2)
      | false =>
        change StateT.run (if (rootedAtInit && !beforeInit.any mayBeSubreaper) = true then _ else _) ctx = Except.ok (out, last) at ran
        simp only [h1, Bool.false_eq_true, ↓reduceIte] at ran
        cases h2 : !k.tasks.toList.any (fun x => !x.2.pfExiting) with
        | true => rw [h2] at ran; cases ran; exact Kept.reparentChildren k _ _
        | false =>
          simp only [h2, Bool.false_eq_true, ↓reduceIte] at ran
          obtain ⟨a, c1, _, ran⟩ := run_bind_ok ran
          -- lean-x86: `ReaperChoice.read` returns the reaper with its validity.
          obtain ⟨reaper, valid⟩ := a
          dsimp only at ran
          cases h4 : (reaper == ProcessId.namespaceInit.val && modeledInit) with
          | true =>
            change StateT.run (if (reaper == ProcessId.namespaceInit.val && modeledInit) = true then _ else _) c1 = Except.ok (out, last) at ran
            simp only [h4, ↓reduceIte] at ran
            obtain ⟨upd1, c2, r1, ran⟩ := run_bind_ok ran
            obtain ⟨⟨upd2, ad⟩, c3, r2, ran⟩ := run_bind_ok ran
            exact ((passOver k _ r1).trans (initAd upd1 r2)).trans (adopt upd2 _ ad ran)
          | false =>
            change StateT.run (if (reaper == ProcessId.namespaceInit.val && modeledInit) = true then _ else _) c1 = Except.ok (out, last) at ran
            simp only [h4, Bool.false_eq_true, ↓reduceIte] at ran
            cases h5 : (k.signalGroup? ⟨reaper⟩).isSome with
            | true =>
              simp only [h5, ↓reduceIte] at ran
              cases hgp : k.process? ⟨reaper⟩ with
              | none => rw [hgp] at ran; cases ran
              | some group =>
                rw [hgp] at ran; dsimp only at ran
                cases h6 : (beforeInit.contains ⟨reaper⟩ && group.childSubreaper.toOption != some false) with
                | false =>
                  change StateT.run (if (beforeInit.contains ⟨reaper⟩ && group.childSubreaper.toOption != some false) = true then _ else _) c1 = Except.ok (out, last) at ran
                  simp only [h6, Bool.false_eq_true, ↓reduceIte] at ran; cases ran
                | true =>
                  change StateT.run (if (beforeInit.contains ⟨reaper⟩ && group.childSubreaper.toOption != some false) = true then _ else _) c1 = Except.ok (out, last) at ran
                  simp only [h6, ↓reduceIte] at ran
                  cases hal : k.aliveThread? ⟨reaper⟩ with
                  | none => rw [hal] at ran; cases ran
                  | some adopter =>
                    rw [hal] at ran; dsimp only at ran
                    obtain ⟨upd1, c2, r1, ran⟩ := run_bind_ok ran
                    have kmod : Kept T G upd1 (if group.childSubreaper.toOption.isNone = true then
                        upd1.modifyProcess ⟨reaper⟩ (fun p => { p with childSubreaper := .known true }) else upd1) := by
                      split <;> first | exact Kept.modifyProcess _ _ _ | exact .refl _
                    exact ((passOver k _ r1).trans kmod).trans (adopt _ _ adopter ran)
            | false =>
              simp only [h5, Bool.false_eq_true, ↓reduceIte] at ran
              let cond7 := rootedAtInit || ((match (k.process? (chain.getLastD task.process)).bind (·.externalParent) with
                  | some (.pid parent) => parent == 0 || parent.toNat == ProcessId.namespaceInit.val
                  | _ => false) && reaper != ProcessId.namespaceInit.val)
              cases h7 : cond7 with
              | true =>
                change StateT.run (if cond7 = true then _ else _) c1 = Except.ok (out, last) at ran
                simp only [h7, ↓reduceIte] at ran; cases ran
              | false =>
                change StateT.run (if cond7 = true then _ else _) c1 = Except.ok (out, last) at ran
                simp only [h7, Bool.false_eq_true, ↓reduceIte] at ran
                obtain ⟨upd1, c2, r1, ran⟩ := run_bind_ok ran
                cases ran
                exact (passOver k _ r1).trans (Kept.reparentChildren upd1 _ _ _)

/-- lean-x86: exit's release stage lifts `releaseDeparted` with `Stop.gap` before
`setReleased`. -/
theorem run_liftGap {α : Type} {e : Except String α} {ctx last : Context} {v : α}
    (ran : (liftM (e.mapError Stop.gap) : SysM α).run ctx = .ok (v, last)) : e = .ok v := by
  cases e with
  | error reason => cases ran
  | ok u => cases ran; rfl

/-- One exit stage of the selected task (a copy of `Receive.SafeOutcome.exitAdvance` at `Kept`). -/
theorem act_advance (work : Task.ExitWork) (clear : Option Bool := none) :
    Walk.Act (Kept T .namespaceInit) (Exit.advance work clear) := by
  intro ctx last out ran0
  unfold Exit.advance at ran0
  obtain ⟨tid, c1, r1, ran1⟩ := run_bind_ok ran0
  obtain ⟨eq1, cur⟩ := run_getCurrent r1
  subst c1
  obtain ⟨task, c2, r2, ran2⟩ := run_bind_ok ran1
  obtain ⟨eq2, fcur⟩ := run_getCurrentTask r2
  subst c2
  have found : ctx.kernel.task? tid = some task := by simpa [KernelData.currentTask?, cur] using fcur
  refine fun ap => ?_
  have tidNe : tid ≠ pid1 := fun eq => ap.away (eq ▸ cur)
  have otherTable : task.fileTable ≠ T := (ap.others tid task tidNe found).1
  have otherPid : task.process ≠ .namespaceInit := (ap.others tid task tidNe found).2
  suffices h : Kept T .namespaceInit ctx.kernel last.kernel from h ap
  obtain ⟨_, c3, r3, ran⟩ := run_bind_ok ran2; cases r3
  cases hst : work.stage with
  | cleanup =>
    simp only [hst] at ran
    split at ran
    · obtain ⟨_, c4, r4, ran⟩ := run_bind_ok ran
      have k4 : Kept T .namespaceInit ctx.kernel c4.kernel :=
        Kept.of_same (.of_stores (Procs.MemoryFrame.scalar_edits (n := 4) r4))
      obtain ⟨_, c5, r5, ran⟩ := run_bind_ok ran; cases r5; cases ran
      dsimp only
      exact k4.trans (Kept.modifyTask_uncurrent tidNe _)
    · split at ran
      · obtain ⟨_, c4, r4, ran⟩ := run_bind_ok ran; cases r4; cases ran
        dsimp only
        exact Kept.modifyTask_uncurrent tidNe _
      · obtain ⟨_, c4, r4, ran⟩ := run_bind_ok ran
        have k4 : Kept T .namespaceInit ctx.kernel c4.kernel :=
          From.cleanup (origin := ctx.kernel) tid task _ (Kept.refl _) r4
        obtain ⟨_, c5, r5, ran⟩ := run_bind_ok ran; cases r5; cases ran
        dsimp only
        exact k4.trans (Kept.modifyTask_uncurrent tidNe _)
  | release =>
    simp only [hst] at ran
    obtain ⟨_, c4, r4, ran⟩ := run_bind_ok ran; cases ran
    have rd := KernelData.releaseDepartedE_of_ok (run_liftGap r4)
    dsimp only
    refine Kept.trans ?_ (Kept.releaseDeparted otherTable rd)
    exact Kept.modifyTask_uncurrent tidNe _
  | notify =>
    simp only [hst] at ran
    let k0 := ctx.kernel.retireSignalTarget task.process tid
    let k1 := if tid == task.process.leaderTid then k0.rememberLeader task.process else k0
    let kt1 := k1.time
    let k2 : KernelData := {
      k1 with
      current := none
      tasks := k1.tasks.erase tid
      time := { kt1 with observations := k1.time.observations.erase (.threadCpu tid) }
    }
    have kk2 : Kept T .namespaceInit ctx.kernel k2 := by
      have a : Kept T .namespaceInit ctx.kernel k0 := Kept.retireSignalTarget _ _ _
      have b : Kept T .namespaceInit k0 k1 := by
        unfold k1; split <;> first | exact Kept.rememberLeader _ _ | exact Kept.refl _
      have c : Kept T .namespaceInit k1 k2 := Kept.depart tidNe rfl rfl rfl
      exact (a.trans b).trans c
    obtain ⟨k3, c4, rRep, ran⟩ := run_bind_ok ran
    have kk3 := kk2.trans (reparent_kept otherPid rRep)
    split at ran
    · obtain ⟨_, c5, r5, ran⟩ := run_bind_ok ran; cases r5; cases ran
      exact kk3
    · obtain ⟨_, c5, r5, ran⟩ := run_bind_ok ran
      split at ran <;> try (cases ran; done)
      rename_i group _
      obtain ⟨⟨k4, evs⟩, c6, rLift, rTail⟩ := run_bind_ok ran
      obtain ⟨_, c7, rMod, rRet⟩ := run_bind_ok rTail; cases rMod; cases rRet
      have fp : k3.finishProcess task.process (group.groupExit.getD work.status)
          (if (tid == task.process.leaderTid) = true then work.status else group.groupExit.getD work.status) =
          .ok (k4, evs) := by
        cases hfp : k3.finishProcess task.process (group.groupExit.getD work.status)
            (if (tid == task.process.leaderTid) = true then work.status else group.groupExit.getD work.status) with
        | error e =>
          simp only [hfp, Except.mapError, liftM, monadLift, MonadLift.monadLift] at rLift
          cases rLift
        | ok pair =>
          simp only [hfp, Except.mapError, liftM, monadLift, MonadLift.monadLift] at rLift
          cases rLift; rfl
      exact kk3.trans (Kept.of_edits (Edits.finished fp))

/-- The exit stages of a thread (a copy of `Receive.Safe.exitRunStages` at `Kept`): a stage runs only
on a thread with exit work, which is not PID 1. -/
theorem From.runStages {origin : KernelData} (tid : Tid)
    (stages : List Task.ExitStage := [.cleanup, .release, .notify]) (clear : Option Bool := none) :
    Walk.From (Kept T .namespaceInit) origin (Exit.runStages tid stages clear) := by
  unfold Exit.runStages
  dsimp only
  refine Walk.From.seq (Walk.From.forIn _ _ _ (fun due _ => ?_)) (fun _ => Walk.From.ret ())
  intro ctx last v prior ran
  obtain ⟨_, c1, r1, ran⟩ := run_bind_ok ran; cases r1
  split at ran
  · rename_i work working
    split at ran
    · obtain ⟨_, c2, r2, ran⟩ := run_bind_ok ran; cases r2
      have kSet : Kept T .namespaceInit ctx.kernel { ctx.kernel with current := some tid } :=
        Kept.select_working working
      obtain ⟨_, c3, r3, ran⟩ := run_bind_ok ran; cases ran
      exact prior.trans (kSet.trans (act_advance _ clear r3))
    · cases ran; exact prior
  · cases ran; exact prior

end ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable
