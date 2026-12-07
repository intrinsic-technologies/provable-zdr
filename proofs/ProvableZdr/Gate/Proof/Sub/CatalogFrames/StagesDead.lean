import ProvableZdr.Gate.Proof.Machine.Quiet.ExitEffects
import ProvableZdr.Gate.Proof.Machine.Quiet.ReplyInodes
import ProvableZdr.Gate.Proof.Machine.Extra.ReleaseTaskRows

/-! # A dead init stays dead across exit stages

`Quiet.Alive k` says PID 1's task is present with no exit work. Exit stages never bring it back:
every task change they make either sets a task's phase to `.exiting` (cleanup, release), removes a
task (notify), or rewrites only a `.blocked` phase (futex wakes, reaping a waited-for child) or
the shared-signal wake bit (SIGCHLD to an adopting parent). None of these turns a task with exit
work into one without, nor adds a task. Release, reparenting and notification leave the task table
alone otherwise. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames.StagesDead
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Files.WriteActions KernelFrame

/-- PID 1 is not alive: its task is absent or carries exit work. -/
abbrev Dead (k : KernelData) : Prop := ¬ Quiet.Alive k

/-- A task change that never clears exit work. -/
abbrev Exiting (f : Task → Task) : Prop := ∀ t, t.exitWork ≠ none → (f t).exitWork ≠ none

theorem dead_of {k : KernelData} (h : ∀ t, k.task? pid1 = some t → t.exitWork ≠ none) : Dead k :=
  fun ⟨t, f, e⟩ => h t f e

theorem Dead.row {k : KernelData} (d : Dead k) {t : Task} (f : k.task? pid1 = some t) :
    t.exitWork ≠ none :=
  fun e => d ⟨t, f, e⟩

theorem exiting_phase {t : Task} (h : t.exitWork ≠ none) : ∃ w, t.phase = .exiting w := by
  unfold Task.exitWork at h
  split at h
  · exact ⟨_, ‹_›⟩
  · exact absurd rfl h

theorem of_tasks {k u : KernelData} (same : u.tasks = k.tasks) (d : Dead k) : Dead u :=
  dead_of fun _ f => d.row (by simpa only [KernelData.task?, same] using f)

theorem modifyTask {k : KernelData} (tid : Tid) {f : Task → Task} (hf : Exiting f) (d : Dead k) :
    Dead (k.modifyTask tid f) := by
  refine dead_of fun t found => ?_
  rw [task?_modifyTask] at found
  split at found
  · subst tid
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
    exact hf old (d.row was)
  · exact d.row found

theorem eraseTask {k u : KernelData} (tid : Tid) (same : u.tasks = k.tasks.erase tid) (d : Dead k) :
    Dead u := by
  refine dead_of fun t found => ?_
  simp only [KernelData.task?, same, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at found
  split at found
  · cases found
  · exact d.row (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using found)

theorem mapTasks {k u : KernelData} (f : Tid → Task → Task) (hf : ∀ id, Exiting (f id))
    (same : u.tasks = k.tasks.map f) (d : Dead k) : Dead u := by
  refine dead_of fun t found => ?_
  simp only [KernelData.task?, same, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at found
  obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
  exact hf _ old (d.row (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using was))

/-! ## Kernel operations -/

theorem reap (k : KernelData) (pid : ProcessId) (d : Dead k) : Dead (k.reapProcess pid) := by
  unfold KernelData.reapProcess
  refine mapTasks _ (fun _ t live => ?_) rfl d
  obtain ⟨w, hp⟩ := exiting_phase live
  simp [Task.exitWork, hp]

theorem wakeWaiter (k : KernelData) (tid : Tid) (d : Dead k) :
    Dead ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k tid) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.wakeWaiter))))
  refine modifyTask tid (fun t live => ?_) d
  obtain ⟨w, hp⟩ := exiting_phase live
  simp [Task.exitWork, hp]

theorem wakeForSignal (k : KernelData) (pid : ProcessId) (t : Tid) (sig : Nat) (d : Dead k) :
    Dead (k.wakeForSignal pid t sig).1 := by
  unfold KernelData.wakeForSignal
  dsimp only [Id.run, pure, bind]
  repeat' first
    | exact d
    | exact modifyTask _ (fun _ h => h) d
    | exact modifyTask _ (fun _ h => h) (of_tasks rfl d)
    | split

theorem reparentChildren_tasks (k : KernelData) (children : List ProcessId) (parent : Option Tid)
    (ext : ExternalParent) : (k.reparentChildren children parent ext).tasks = k.tasks := by
  unfold KernelData.reparentChildren
  apply List.foldlRecOn (motive := fun u : KernelData => u.tasks = k.tasks) _ _ rfl
  exact fun _ held _ _ => held

theorem prepare {k u : KernelData} {pid : ProcessId} {q : Bool}
    (h : k.prepareParentNotification pid = .ok (u, q)) (d : Dead k) : Dead u := by
  unfold KernelData.prepareParentNotification at h
  dsimp only [bind, Except.bind, pure, Except.pure] at h
  repeat' first
    | (cases h; exact d)
    | (cases h; exact of_tasks rfl d)
    | (cases h; split <;> first | exact reap _ _ d | exact d)
    | contradiction
    | split at h

theorem queued {k next : KernelData} {pid allocated answers remaining}
    (got : k.queueParentNotification pid allocated answers = some (next, remaining)) (d : Dead k) :
    Dead next := by
  unfold KernelData.queueParentNotification at got
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at got
  obtain ⟨child, _, status, _, owner, _, task, _, parent, _, leader, _, packet⟩ := got
  have done (info : Signal.Info) (dumped : Option Bool) (rest : List Answer) :
      let w := (k.wakeForSignal task.process owner Signal.SIGCHLD).1
      let p := w.modifyProcess task.process fun g => {g with sharedPending := g.sharedPending ++ [info]}
      let n := p.modifyProcess pid fun g => {g with coreDumped := dumped}
      (if (parent.action Signal.SIGCHLD).flags &&& Signal.SA_NOCLDWAIT != 0 then n.reapProcess pid else n, rest) =
        (next, remaining) → Dead next := by
    dsimp only; intro eq
    have first := congrArg Prod.fst eq; dsimp only at first
    have base : Dead (((k.wakeForSignal task.process owner Signal.SIGCHLD).1.modifyProcess
        task.process fun g => {g with sharedPending := g.sharedPending ++ [info]}).modifyProcess
        pid fun g => {g with coreDumped := dumped}) :=
      of_tasks rfl (wakeForSignal k task.process owner Signal.SIGCHLD d)
    split at first <;> rw [← first]
    · exact reap _ _ base
    · exact base
  split at packet <;> try simp only [Option.bind_some, Option.some.injEq] at packet
  all_goals first | exact done _ _ _ packet | contradiction | skip
  obtain ⟨_, _, report⟩ := Option.bind_eq_some_iff.mp packet
  split at report <;> first | exact done _ _ _ (Option.some.inj report) | skip
  split at report <;> first | exact done _ _ _ (Option.some.inj report) | contradiction

theorem finished {k u : KernelData} {pid : ProcessId} {st nst : ExitStatus} {es : List Event}
    (h : k.finishProcess pid st nst = .ok (u, es)) (d : Dead k) : Dead u := by
  unfold KernelData.finishProcess at h
  dsimp only [bind, Except.bind, pure, Except.pure] at h
  cases prep : (k.modifyProcess pid fun p => { p with groupExit := some st, leaderExitStatus := some nst }).prepareParentNotification pid with
  | error e => rw [prep] at h; cases h
  | ok pair =>
    obtain ⟨s', q⟩ := pair
    rw [prep] at h
    have mp := prepare prep (of_tasks rfl d)
    dsimp only at h
    split at h
    · cases h; exact of_tasks rfl mp
    · cases h; exact mp

theorem stores {k u : KernelData} (h : StoreEdits k u) : u.tasks = k.tasks := by
  induction h with
  | refl => rfl
  | page copied =>
    unfold KernelData.copyFilePage at copied
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copied
    obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := copied
    rfl
  | backing _ _ => rfl
  | trans _ _ a b => exact b.trans a

theorem retired (k : KernelData) (tid : Tid) (pid : ProcessId) (d : Dead k) :
    Dead (VM.retireExitTask k tid pid) := by
  have signal : (k.retireSignalTarget pid tid).tasks = k.tasks := by
    unfold KernelData.retireSignalTarget
    split <;> rfl
  have leader (v : KernelData) : (v.rememberLeader pid).tasks = v.tasks := by
    unfold KernelData.rememberLeader
    simp only [Id.run]
    split <;> rfl
  unfold VM.retireExitTask
  refine eraseTask tid rfl (of_tasks ?_ d)
  split <;> simp only [leader, signal]

/-! ## Departed-resource release keeps the task table -/

private class KernelOf (α : Type) where
  get : α → KernelData

private instance : KernelOf KernelData := ⟨id⟩
private instance : KernelOf (KernelData × List Event) := ⟨Prod.fst⟩
private instance {α} [KernelOf α] : KernelOf (ForInStep α) :=
  ⟨fun x => match x with | .done a | .yield a => KernelOf.get a⟩

local macro "rowsFn%" nm:ident : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Machine.Extra.ReleaseTaskRows
  (`ProvableZdr.Gate.Proof.Extra.KernelStop ++ nm.getId.eraseMacroScopes)))

theorem releaseDeparted_tasks {k u : KernelData} {departed : List Task} {es : List Event}
    (ran : k.releaseDepartedE departed = .ok (u, es)) : u.tasks = k.tasks :=
  KernelData.releaseDeparted_rec (fun g => g.tasks = k.tasks) rfl
    (fun _ _ _ _ h _ _ _ => h)
    (fun g file h => (ProvableZdr.Gate.Proof.Quiet.releaseOpenFile_quiet g file).tasks.trans h)
    (fun _ _ h => h) (fun _ _ h => h) (KernelData.releaseDepartedE_ok ran).1

/-! ## Reparenting returns a kernel with init still dead -/

private structure Returns {α : Type} (P : α → Prop) (m : SysM α) : Prop where
  holds : ∀ {c last : Context} {v}, m.run c = .ok (v, last) → P v

private theorem Returns.ret {α} {P : α → Prop} {x} (ok : P x) : Returns P (pure x) := by
  constructor; rintro _ _ _ ⟨⟩; exact ok

private theorem Returns.stop {α} {P : α → Prop} (e : Stop) : Returns P (throw e) := by
  constructor; rintro _ _ _ ⟨⟩

private theorem Returns.seq {α β} {P : α → Prop} {Q : β → Prop} {m : SysM α} {f : α → SysM β}
    (pre : Returns P m) (rest : ∀ a, P a → Returns Q (f a)) : Returns Q (m >>= f) := by
  constructor
  intro c last b run
  obtain ⟨a, mid, one, two⟩ := run_bind_ok run
  exact (rest a (pre.holds one)).holds two

private theorem Returns.tail {α β} {P : β → Prop} {m : SysM α} {f : α → SysM β}
    (rest : ∀ a, Returns P (f a)) : Returns P (m >>= f) :=
  Returns.seq (P := fun _ => True) ⟨fun _ => trivial⟩ (fun a _ => rest a)

private theorem Returns.either {α} {P : α → Prop} (c : Prop) [Decidable c] {a b : SysM α}
    (left : c → Returns P a) (right : ¬c → Returns P b) : Returns P (if c then a else b) := by
  split <;> first | exact left ‹_› | exact right ‹_›

private theorem Returns.loop {α β} (P : β → Prop) (items : List α) (b : β)
    {f : α → β → SysM (ForInStep β)}
    (initial : P b) (each : ∀ x acc, P acc → Returns (fun s => P s.value) (f x acc)) :
    Returns P (forIn items b f) := by
  induction items generalizing b with
  | nil => exact Returns.ret initial
  | cons x xs ih =>
    rw [List.forIn_cons]
    with_reducible refine Returns.seq (Q := P) (each x b initial) ?_
    rintro (v | v) kept
    · exact Returns.ret kept
    · exact ih _ kept

local macro "exfn " nm:ident : term => pure (Lean.mkIdent
  (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit (`LinuxUser.Syscalls.Exit ++ nm.getId.eraseMacroScopes)))
local macro "unfold_exit " nm:ident : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit
    (`LinuxUser.Syscalls.Exit ++ nm.getId.eraseMacroScopes))))

private theorem group {k : KernelData} (pid : ProcessId) (f : Process → Process) (d : Dead k) :
    Dead (k.modifyProcess pid f) :=
  of_tasks rfl d

private theorem children {k : KernelData} (cs parent ext) (d : Dead k) :
    Dead (k.reparentChildren cs parent ext) :=
  of_tasks (reparentChildren_tasks k cs parent ext) d

private theorem prepared (k : KernelData) (pid) (d : Dead k) :
    Returns (fun p : KernelData × Bool => Dead p.1)
      (liftM ((k.prepareParentNotification pid).mapError Stop.gap)) := by
  constructor
  intro c last v ran
  cases got : k.prepareParentNotification pid with
  | error e => rw [got] at ran; contradiction
  | ok p =>
    rcases p with ⟨u, q⟩
    rw [got] at ran; cases ran; exact prepare got d

private theorem passed (k : KernelData) (ancestors) (d : Dead k) :
    Returns Dead ((exfn passOverAncestors) k ancestors) := by
  unfold_exit passOverAncestors
  with_reducible refine Returns.seq (P := Dead) ?_ (fun v ok => Returns.ret ok)
  with_reducible refine Returns.loop Dead ancestors k d ?_
  intro x acc ok
  repeat' first
    | (refine Returns.ret ?_; exact ok)
    | (refine Returns.ret ?_; exact of_tasks rfl ok)
    | exact Returns.stop _
    | with_reducible refine Returns.tail (fun _ => ?_)
    | dsimp only
    | split

private theorem adopter (k : KernelData) (d : Dead k) :
    Returns (fun p : KernelData × Tid => Dead p.1) ((exfn initAdopter) k) := by
  unfold_exit initAdopter
  repeat' first
    | (refine Returns.ret ?_; exact d)
    | (refine Returns.ret ?_; exact of_tasks rfl d)
    | exact Returns.stop _
    | with_reducible refine Returns.tail (fun _ => ?_)
    | dsimp only
    | split

/-- Copy of `readWith_ok` in `ProvableZdr.Gate.Proof.Files.RefEngine` (private there). -/
private theorem readWith_ok {α : Type} {reader : List Answer → Option (α × List Answer)}
    {c l : Context} {v : α} (ran : (readWith reader).run c = .ok (v, l)) :
    ∃ rest, reader c.answers = some (v, rest) ∧ l = { c with answers := rest } := by
  unfold readWith at ran
  obtain ⟨c0, m0, hget, ran⟩ := run_bind_ok ran
  cases hget
  split at ran
  · next value rest heq =>
    obtain ⟨_, m1, rm, rfin⟩ := run_bind_ok ran
    cases rm; cases rfin
    exact ⟨rest, heq, rfl⟩
  · cases ran

/-- The queued SIGCHLD notification is read with `readWith`; the kernel it gives keeps init dead. -/
private theorem readQueued {k : KernelData} (pid allocated) (d : Dead k) :
    Returns Dead (readWith (k.queueParentNotification pid allocated)) := by
  constructor
  intro c last v ran
  obtain ⟨rest, got, -⟩ := readWith_ok ran
  exact queued got d

private theorem adopted (k : KernelData) (cs adopter) (d : Dead k) :
    Returns Dead ((exfn adoptChildren) k cs adopter) := by
  unfold_exit adoptChildren
  have start := children (k := k) cs (some adopter) .unknown d
  have finish (kernel : KernelData) (rest : List ProcessId) (ok : Dead kernel) :
      Returns Dead ((forIn rest kernel fun pid (acc : KernelData) => do
        let packet ← liftM ((acc.prepareParentNotification pid).mapError Stop.gap)
        pure (ForInStep.yield packet.1)) >>= fun (u : KernelData) => pure u) := by
    refine Returns.seq (P := Dead) ?_ (fun v held => Returns.ret held)
    apply Returns.loop Dead rest kernel ok
    intro pid acc held
    exact Returns.seq (prepared acc pid held) (fun ⟨_, _⟩ safe => Returns.ret safe)
  dsimp only
  split
  · refine Returns.seq (prepared _ _ start) ?_
    rintro ⟨next, q⟩ ok
    dsimp only
    split
    · repeat' first
        | (exact finish _ _ (by assumption))
        | exact Returns.stop _
        | (with_reducible refine Returns.seq (readQueued _ _ start) (fun _ held => ?_))
        | (with_reducible refine Returns.tail (fun _ => ?_))
        | dsimp only
        | split
    · exact finish _ _ ok
  · exact Returns.ret start

private theorem reparent_held (k : KernelData) (tid : Tid) (task : Task) (d : Dead k) :
    Returns Dead ((exfn reparent) k tid task) := by
  unfold_exit reparent
  dsimp only
  repeat' first
    | (intro item acc held)
    | (with_reducible refine Returns.seq (P := fun _ => False) (Returns.stop _) (fun _ h => nomatch h))
    | (with_reducible refine Returns.ret ?_; first | exact d | exact held | exact of_tasks rfl d)
    | (with_reducible refine Returns.ret (children _ _ _ ?_); first | exact d | exact of_tasks rfl d)
    | (with_reducible refine Returns.ret (reap _ _ ?_); exact held)
    | with_reducible refine Returns.either _ (fun _ => ?_) (fun _ => ?_)
    | (with_reducible refine Returns.seq (Returns.loop Dead _ _ (by assumption) ?_) (fun v hv => ?_))
    | (with_reducible refine Returns.ret ?_; assumption)
    | (with_reducible refine Returns.ret ?_; exact children _ _ _ (by assumption))
    | (with_reducible refine adopted _ _ _ ?_; first | assumption | split <;> assumption)
    | (with_reducible refine adopted _ _ _ (group _ _ ?_); assumption)
    | with_reducible exact Returns.stop _
    | (with_reducible refine Returns.seq (passed _ _ (by assumption)) (fun _ held => ?_))
    | (with_reducible refine Returns.seq (adopter _ (by assumption)) (fun p held => ?_); rcases p with ⟨_, _⟩)
    | (with_reducible refine Returns.tail (fun _ => ?_))
    | dsimp only
    | split
  all_goals apply Returns.ret
  all_goals first
    | assumption
    | exact d
    | exact of_tasks rfl d
    | exact children _ _ _ d
    | exact reap _ _ (by assumption)
    | solve_by_elim

theorem reparent {k u : KernelData} {tid t ctx last} (d : Dead k)
    (ran : ((exfn reparent) k tid t).run ctx = .ok (u, last)) : Dead u :=
  (reparent_held k tid t d).holds ran

/-! ## Exit stages -/

instance : Quiet.ExitCleanup.Operations Dead where
  stores old h := of_tasks (stores h) old
  wake tid old := wakeWaiter _ tid old

private theorem loop {α β : Type} (xs : List α) (b : β)
    {f : α → β → SysM (ForInStep β)} (each : ∀ a y, KernelKeeps Dead (f a y)) :
    KernelKeeps Dead (forIn xs b f) := by
  induction xs generalizing b with
  | nil => rw [List.forIn_nil]; exact KernelKeeps.ret _
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine KernelKeeps.seq (each x b) ?_
    rintro (y | y)
    · exact KernelKeeps.ret _
    · exact ih _

private theorem inspect {α : Type} {f : Context → SysM α}
    (rest : ∀ c, Dead c.kernel → KernelKeeps Dead (f c)) : KernelKeeps Dead (get >>= f) :=
  fun {ctx _ _} prior ran => rest ctx prior prior (Transfers.run_get_bind ran)

private theorem putDead {u : KernelData} (held : Dead u) : KernelKeeps Dead (setKernel u) := by
  rintro _ _ _ _ ⟨⟩
  exact held

private theorem store (addr value) : KernelKeeps Dead (writeUser32 addr value) :=
  fun prior ran => of_tasks (stores (StoreEdits.write32 ran)) prior

private theorem setExiting (tid : Tid) (w : Task.ExitWork) : KernelKeeps Dead (modifyKernel fun k =>
    { k.modifyTask tid (fun t => { t with phase := .exiting w }) with current := none }) := by
  rintro ctx _ _ prior ⟨⟩
  exact modifyTask tid (fun _ _ => by simp [Task.exitWork]) prior

local macro "dead_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact KernelKeeps.current
  | with_reducible exact KernelKeeps.task
  | with_reducible exact KernelKeeps.getState
  | with_reducible exact KernelKeeps.answer
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible apply store
  | with_reducible apply setExiting
  | with_reducible apply Quiet.ExitCleanup.cleanup (I := Dead)
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

theorem advance (work : Task.ExitWork) (clear : Option Bool) :
    KernelKeeps Dead (Exit.advance work clear) := by
  unfold Exit.advance
  refine KernelKeeps.seq KernelKeeps.current fun tid => ?_
  refine KernelKeeps.seq KernelKeeps.task fun t => ?_
  apply inspect
  intro ctx prior
  dsimp +zetaHave only
  cases stage : work.stage with
  | cleanup => dsimp +zetaHave only; repeat' dead_step
  | release =>
    intro c last out _ ran
    obtain ⟨u, mid, rel, rest⟩ := run_bind_ok ran
    have done_ : last.kernel = u := by
      first
        | (cases rest; rfl)
        | (rw [setReleased_run] at rest; cases rest; rfl)
    rw [done_]
    exact of_tasks (releaseDeparted_tasks (KernelData.releaseDepartedE_of_ok (Walk.run_liftM_gap rel)))
      (of_tasks rfl (modifyTask tid (fun _ _ => by simp [Task.exitWork]) prior))
  | notify =>
    intro c last out _ ran
    obtain ⟨v, mid, reparented, rest⟩ := run_bind_ok ran
    have h : Dead v := reparent (retired ctx.kernel tid t.process prior) reparented
    split at rest
    · obtain ⟨_, _, set, done_⟩ := run_bind_ok rest
      cases set; cases done_; exact h
    · obtain ⟨_, _, _, rest⟩ := run_bind_ok rest
      split at rest
      · obtain ⟨⟨k, es⟩, _, fin, rest⟩ := run_bind_ok rest
        obtain ⟨_, _, update, done_⟩ := run_bind_ok rest
        cases update; cases done_
        exact finished (Walk.run_liftM_gap fin) h
      · obtain ⟨_, _, bad, _⟩ := run_bind_ok rest; cases bad

theorem runStages (tid : Tid) (stages : List Task.ExitStage) (clear : Option Bool) :
    KernelKeeps Dead (Exit.runStages tid stages clear) := by
  unfold Exit.runStages
  dsimp +zetaHave only
  refine KernelKeeps.seq (loop _ _ (fun _ _ => ?_)) fun _ => KernelKeeps.ret _
  apply inspect
  intro c held
  repeat' first
    | with_reducible apply advance
    | (refine putDead ?_; exact of_tasks rfl held)
    | dead_step

/-- Once init is dead (its task absent, or present with exit work), exit stages never bring it
back. -/
theorem stages_dead (tid : Tid) (stages : List Task.ExitStage) (clear : Option Bool) :
    Files.WriteActions.KernelKeeps (fun u => ¬ Quiet.Alive u) (Exit.runStages tid stages clear) :=
  runStages tid stages clear

end ProvableZdr.Gate.Proof.Sub.CatalogFrames.StagesDead
