import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.WritePiece
import ProvableZdr.Gate.Proof.Sub.ChildFit.FitAt
import ProvableZdr.Gate.Proof.Sub.ChildFit.Dispatch
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrack
import ProvableZdr.Gate.LinuxLemmas.Close

/-!
# Piece H: the accepted retry of a child's blocked call

`resume_piece : FatalCalm → DispatchCalm → FitAt → ResumePiece`. A blocked child outside `/engine`
waits in `pause` or in a pipe write (`ChildTrack.childWait_of_blocked`). `Syscalls.resume` selects
the child with its saved entry, runs the wait's step, records the outcome, restores the old
selection and releases what the wait held, under `withDriverReleaseOnCompletion` and
`growingStacks`.

The old selection may be PID 1 or no task, so `Fit` (whose `cur` excludes PID 1) does not hold
before the switch or after the restoration. The walk outside the wait's step carries `Fit` of the
kernel with the selection cleared (`Idle`, `MildFrom`). The step itself runs with the child selected
and is `Calm`: `pause` returns at once, the interrupt runs `Pipe.interruptWrite`, and the retry runs
`Pipe.writePass` (piece D's `writePass_calm`, with `SIGPIPE` through `FatalCalm`).
-/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs
open Sub.ChildFit
open ProvableZdr.Gate.Proof.Sub.ExecIsolation (GateChildResume)

set_option quotPrecheck false
local notation "GetPipe" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe
expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe as getPipe_def

variable {T : FileTableId}

/-! ## `Fit` without the selection -/

/-- The kernel with no task selected. -/
abbrev Idle (k : KernelData) : KernelData := { k with current := none }

theorem idle_keeps (k : KernelData) : Keeps T (Idle k) k := Keeps.of_eq rfl rfl rfl rfl rfl

theorem keeps_idle (k : KernelData) : Keeps T k (Idle k) := Keeps.of_eq rfl rfl rfl rfl rfl

theorem idle_step {k u : KernelData} (fit : Fit T (Idle k)) (keeps : Keeps T k u) :
    Fit T (Idle u) :=
  fit.keeps (((idle_keeps k).trans keeps).trans (keeps_idle u)) (by intro _ h; cases h)

theorem of_idle {k : KernelData} (fit : Fit T (Idle k))
    (cur : ∀ t, k.current = some t → t ≠ pid1) : Fit T k :=
  fit.keeps (idle_keeps k) cur

/-! ## Releases without the selection (adapted from `Release.lean`) -/

theorem release_one0 {k : KernelData} (fit : Fit T (Idle k)) (id : OpenFileId) :
    Keeps T k (k.releaseOpenFile id) ∧ (k.releaseOpenFile id).sockets = k.sockets := by
  rw [KernelData.releaseOpenFile_eq]
  by_cases held : k.openFileHeld id = true
  · simp only [held, ↓reduceIte]
    exact ⟨.refl _, by simp⟩
  · simp only [held, ↓reduceIte, Bool.false_eq_true]
    have plain : Keeps T k (VM.releasedFileResources k id) ∧
        (VM.releasedFileResources k id).sockets = k.sockets :=
      ⟨(Keeps.released (T := T) ((idle_keeps (T := T) k).noKvm fit.clean) id).1,
        KernelData.releasedFileResources_sockets k id⟩
    cases found : k.openFiles.openFiles.get? id with
    | none =>
      simp only [Option.map_none]
      exact plain
    | some file =>
      simp only [Option.map_some]
      cases target : file.target with
      | socket sock => exact (held (((idle_keeps k).pinned fit.pinned).held found target)).elim
      | _ =>
        simp only [OpenTarget.testSocket]
        exact plain

theorem release_list0 {k u : KernelData} {ids : List OpenFileId} (fit : Fit T (Idle k))
    (ran : ids.foldlM (fun current file => current.releaseOpenFileChecked file) k = .ok u) :
    Keeps T k u ∧ u.sockets = k.sockets :=
  KernelData.releaseFold_trans (fun a b => Keeps T a b ∧ b.sockets = a.sockets) ⟨.refl _, rfl⟩
    (fun _ file ⟨keeps, sockets⟩ _ =>
      have step := release_one0 (idle_step fit keeps) file
      ⟨keeps.trans step.1, step.2.trans sockets⟩) ran

/-! ## The walk outside the wait's step -/

/-- From origin `o`, whose `Idle` kernel is `Fit`: the run keeps `Keeps T o` and appends only
silent events, whatever task is selected. -/
def MildFrom (T : FileTableId) (o : KernelData) {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx : Context} {v : α} {last : Context}, Fit T (Idle o) → Keeps T o ctx.kernel →
    op.run ctx = .ok (v, last) → Keeps T o last.kernel ∧ Emits ctx last

/-- `MildFrom` from the one state `c` that a continuation of `get` runs from. -/
def MildAt (T : FileTableId) (o : KernelData) (c : Context) {α : Type} (op : SysM α) : Prop :=
  ∀ (v : α) (last : Context), Fit T (Idle o) → Keeps T o c.kernel →
    op.run c = .ok (v, last) → Keeps T o last.kernel ∧ Emits c last

namespace MildFrom

variable {o : KernelData}

theorem seq {α β : Type} {op : SysM α} {f : α → SysM β}
    (first : MildFrom T o op) (next : ∀ v, MildFrom T o (f v)) : MildFrom T o (op >>= f) := by
  intro ctx v last fo kc ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  obtain ⟨k1, e1⟩ := first fo kc left
  obtain ⟨k2, e2⟩ := next x fo k1 right
  exact ⟨k2, e1.trans e2⟩

theorem ret {α : Type} (x : α) : MildFrom T o (pure x : SysM α) := by
  rintro ctx _ _ _ kc ⟨⟩
  exact ⟨kc, .refl _⟩

theorem stop {α : Type} (err : Stop) : MildFrom T o (throw err : SysM α) := by
  rintro _ _ _ _ _ ⟨⟩

theorem getState : MildFrom T o (get : SysM Context) := by
  rintro ctx _ _ _ kc ⟨⟩
  exact ⟨kc, .refl _⟩

theorem answer : MildFrom T o readAnswer := by
  rintro ⟨k, answers, events, failed, cpu⟩ _ _ _ kc ran
  cases answers <;> cases ran
  exact ⟨kc, .refl _⟩

theorem branch {α : Type} (c : Prop) [Decidable c] (yes no : SysM α)
    (left : MildFrom T o yes) (right : MildFrom T o no) :
    MildFrom T o (if c then yes else no) := by
  split <;> assumption

theorem getContext {α : Type} (f : Context → SysM α)
    (next : ∀ c, Keeps T o c.kernel → MildFrom T o (f c)) : MildFrom T o (get >>= f) :=
  fun fo kc ran =>
    next _ kc fo kc (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

/-- A `get` whose continuation keeps `Keeps T o` and is silent from the state it read. -/
theorem getAt {α : Type} {f : Context → SysM α} (next : ∀ c, MildAt T o c (f c)) :
    MildFrom T o (get >>= f) :=
  fun fo kc ran =>
    next _ _ _ fo kc (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

/-- An update of the selected task that keeps its descriptor table (as `Calm.modify_current`). -/
theorem modify_current (f : Task → Task) (table : ∀ t, (f t).fileTable = t.fileTable) :
    MildFrom T o (modifyCurrentTask f) := by
  intro ctx value last _ kc ran
  obtain ⟨tid, task, current, found, kernel⟩ := run_modifyCurrentTask ran
  have keeps : Keeps T ctx.kernel (ctx.kernel.setTask tid (f task)) :=
    Keeps.setTask found (table task)
  have events : last.events = ctx.events := by
    unfold modifyCurrentTask at ran
    obtain ⟨_, c1, first, rest1⟩ := run_bind_ok ran
    obtain ⟨eq1, _⟩ := run_getCurrent first
    subst eq1
    obtain ⟨_, c2, second, rest2⟩ := run_bind_ok rest1
    obtain ⟨eq2, _⟩ := run_getCurrentTask second
    subst eq2
    cases rest2
    rfl
  rw [kernel]
  exact ⟨kc.trans keeps, .of_eq events⟩

/-- The switch to the resumed task `u` and the wait's step, `Calm` from `u`. -/
theorem switch {α β : Type} {u : KernelData} {body : SysM β} {rest : β → SysM α}
    (keeps : Fit T (Idle o) → Keeps T o u) (cur : ∀ t, u.current = some t → t ≠ pid1)
    (calm : ∀ {c : Context} {x : β} {m : Context}, Fit T u → c.kernel = u →
      body.run c = .ok (x, m) → Fit T m.kernel ∧ Keeps T u m.kernel ∧ Emits c m)
    (next : ∀ x, MildFrom T o (rest x)) :
    MildFrom T o (setKernel u >>= fun _ => body >>= rest) := by
  intro ctx v last fo _ ran
  obtain ⟨_, c1, setRan, ran⟩ := run_bind_ok ran
  cases setRan
  obtain ⟨x, mid, bodyRan, restRan⟩ := run_bind_ok ran
  have ku := keeps fo
  have fu : Fit T u := of_idle (idle_step fo ku) cur
  obtain ⟨_, k2, e2⟩ := calm fu rfl bodyRan
  obtain ⟨k3, e3⟩ := next x fo (ku.trans k2) restRan
  exact ⟨k3, (Emits.of_eq rfl).trans (e2.trans e3)⟩

/-- The switch to `u` alone, where the wait's step reduced away (`pause` returns at once). -/
theorem setAt {u : KernelData} (keeps : Fit T (Idle o) → Keeps T o u) :
    MildFrom T o (setKernel u) := by
  intro ctx v last fo _ ran
  cases ran
  exact ⟨keeps fo, Emits.of_eq rfl⟩

end MildFrom

namespace MildAt

variable {o : KernelData} {c : Context}

theorem ofFrom {α : Type} {op : SysM α} (walk : MildFrom T o op) : MildAt T o c op :=
  fun _ _ fo kc ran => walk fo kc ran

theorem seqFrom {α β : Type} {op : SysM α} {f : α → SysM β}
    (first : MildAt T o c op) (next : ∀ v, MildFrom T o (f v)) : MildAt T o c (op >>= f) := by
  intro v last fo kc ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  obtain ⟨k1, e1⟩ := first x mid fo kc left
  obtain ⟨k2, e2⟩ := next x fo k1 right
  exact ⟨k2, e1.trans e2⟩

/-- A `get` inside a pinned walk reads the pinned state itself. -/
theorem getAt {α : Type} {f : Context → SysM α} (next : MildAt T o c (f c)) :
    MildAt T o c (get >>= f) :=
  fun v last fo kc ran =>
    next v last fo kc (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

theorem stop {α : Type} (err : Stop) : MildAt T o c (throw err : SysM α) := by
  intro _ _ _ _ ran
  cases ran

/-- The release tail (`resumeStep`): the checked release fold from the read state, with the
selection replaced, keeps the sockets, so `setReleased` emits nothing. -/
theorem release {sel : Option Tid} {ids : List OpenFileId} {released : KernelData}
    (fold : ids.foldlM (fun (current : KernelData) file => current.releaseOpenFileChecked file)
      { c.kernel with current := sel } = .ok released) :
    MildAt T o c (setReleased released) := by
  intro v last fo kc ran
  rw [setReleased_run] at ran
  cases ran
  have keeps : Keeps T o { c.kernel with current := sel } :=
    kc.trans (Keeps.of_eq rfl rfl rfl rfl rfl)
  obtain ⟨k2, same⟩ := release_list0 (idle_step fo keeps) fold
  have sockets : released.sockets = c.kernel.sockets := same
  refine ⟨keeps.trans k2, .of_eq ?_⟩
  show c.events ++ KernelData.releaseOutputs c.kernel released = c.events
  rw [KernelData.releaseOutputs_of_sockets sockets, List.append_nil]

end MildAt

/-- One structural step of a `MildFrom` walk. -/
macro "mild_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact MildFrom.getState
  | with_reducible exact MildFrom.answer
  | with_reducible apply MildFrom.ret
  | with_reducible apply MildFrom.stop
  | with_reducible refine MildFrom.getContext _ (fun _ _ => ?_)
  | with_reducible refine MildFrom.seq ?_ (fun _ => ?_)
  | with_reducible apply MildFrom.branch
  | split)

theorem MildFrom.task {o : KernelData} : MildFrom T o getCurrentTask := by
  unfold getCurrentTask; repeat' mild_step

theorem MildFrom.readNext {o : KernelData} (a : Answer) : MildFrom T o (readIfNext a) := by
  have discardMild : MildFrom T o (discard readAnswer : SysM PUnit) := by
    rintro ⟨k, answers, events, failed, cpu⟩ _ _ _ kc ran
    cases answers <;> cases ran
    exact ⟨kc, .refl _⟩
  unfold readIfNext peekAnswer?
  repeat' first | exact discardMild | mild_step

/-! ## The wait's step -/

theorem calm_getPipe (file : OpenFileId) : Calm T (GetPipe file) := by
  rw [getPipe_def]; repeat' calm_step

theorem getPipe_run {file : OpenFileId} {c m : Context} {x : OpenFile × PipeId}
    (ran : (GetPipe file).run c = .ok (x, m)) : m = c := by
  rw [getPipe_def] at ran
  have r := Transfers.run_get_bind ran
  try dsimp only at r
  split at r <;> (try split at r) <;> first | (cases r; rfl) | cases r

theorem interruptWrite_calm (file : OpenFileId) (written : Nat) :
    Calm T (Pipe.interruptWrite file written) := by
  unfold Pipe.interruptWrite
  repeat' first
    | with_reducible exact calm_getPipe _
    | with_reducible exact calm_pipeOf _
    | with_reducible exact calm_notifyAfterWrite _ _
    | calm_step

theorem resumeWrite_calm (fatal : FatalCalm) (file : OpenFileId) (buffers : List UserBuffer)
    (count written : Nat) {ctx last : Context} {v : Outcome} (fit : Fit T ctx.kernel)
    (own : OwnGroup ctx.kernel)
    (ran : (Pipe.resumeWrite file buffers count written).run ctx = .ok (v, last)) :
    Fit T last.kernel ∧ Keeps T ctx.kernel last.kernel ∧ Emits ctx last := by
  unfold Pipe.resumeWrite at ran
  obtain ⟨⟨opened, id⟩, c1, got, rest⟩ := run_bind_ok ran
  have same := getPipe_run got
  subst c1
  dsimp only at rest
  exact writePass_calm fatal _ _ _ _ _ _ _ fit own rest

theorem calm_at {β : Type} {body : SysM β} {u : KernelData} (calm : Calm T body) :
    ∀ {c : Context} {x : β} {m : Context}, Fit T u → c.kernel = u →
      body.run c = .ok (x, m) → Fit T m.kernel ∧ Keeps T u m.kernel ∧ Emits c m := by
  intro c x m fu hc ran
  subst hc
  exact calm fu ran

/-- Every task leads its own group, so a selected child's group is not PID 1's. -/
theorem own_of_leaders {k : KernelData} {tid : Tid} (leaders : Procs.TaskLeaders k)
    (cur : k.current = some tid) (other : tid ≠ pid1) : OwnGroup k := by
  intro tid' t t1 sel found f1 same
  rw [cur] at sel
  cases sel
  rw [leaders _ _ found, leaders _ _ f1] at same
  have hv : pid1.val = tid.val := congrArg ProcessId.val same
  exact other (by cases tid; exact (congrArg Tid.mk hv).symm)

theorem started_leaders {k : KernelData} {tid : Tid} {task : Task} {entry : SyscallEntry}
    (leaders : Procs.TaskLeaders k) (found : k.task? tid = some task) :
    Procs.TaskLeaders
      (({ k with current := some tid } : KernelData).setTask tid { task with phase := .syscall entry }) := by
  intro id t h
  rw [task?_setTask] at h
  split at h
  · rename_i eq
    subst eq
    cases h
    exact leaders tid task found
  · exact leaders _ _ h

theorem resumeWrite_at (fatal : FatalCalm) {k : KernelData} {tid : Tid} {task : Task}
    {entry : SyscallEntry} (leaders : Procs.TaskLeaders k) (found : k.task? tid = some task)
    (other : tid ≠ pid1) (file : OpenFileId) (buffers : List UserBuffer) (count written : Nat) :
    ∀ {c : Context} {x : Outcome} {m : Context},
      Fit T (({ k with current := some tid } : KernelData).setTask tid
        { task with phase := .syscall entry }) →
      c.kernel = (({ k with current := some tid } : KernelData).setTask tid
        { task with phase := .syscall entry }) →
      (Pipe.resumeWrite file buffers count written).run c = .ok (x, m) →
      Fit T m.kernel ∧ Keeps T (({ k with current := some tid } : KernelData).setTask tid
        { task with phase := .syscall entry }) m.kernel ∧ Emits c m := by
  intro c x m fu hc ran
  have own : OwnGroup c.kernel := hc ▸ own_of_leaders (started_leaders leaders found) rfl other
  have r := resumeWrite_calm fatal _ _ _ _ (hc ▸ fu) own ran
  rw [hc] at r
  exact r

theorem started_keeps {k : KernelData} {tid : Tid} {task : Task} {entry : SyscallEntry}
    (found : k.task? tid = some task) :
    Keeps T k (({ k with current := some tid } : KernelData).setTask tid
      { task with phase := .syscall entry }) :=
  (Keeps.of_eq (T := T) (k := k) (u := ({ k with current := some tid } : KernelData))
    rfl rfl rfl rfl rfl).trans
    (Keeps.setTask (new := { task with phase := .syscall entry }) found rfl)

theorem started_current {k : KernelData} {tid : Tid} {task : Task} {entry : SyscallEntry}
    (other : tid ≠ pid1) : ∀ t, (({ k with current := some tid } : KernelData).setTask tid
      { task with phase := .syscall entry }).current = some t → t ≠ pid1 := by
  intro t h
  have e : some tid = some t := h
  cases e
  exact other

/-! ## The resume step -/

/-- The waits of a blocked child outside `/engine` (`ChildTrack.childWait_of_blocked`). -/
def Waits (tid : Tid) (k : KernelData) : Prop :=
  ∀ task entry wait, k.task? tid = some task → task.phase = .blocked entry wait →
    wait = .pause ∨ ∃ f b n d, wait = .pipeWrite f b n d

theorem ite_bind' {α β : Type} (c : Prop) [Decidable c] (a b : SysM α) (f : α → SysM β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by
  split <;> rfl

set_option maxHeartbeats 4000000 in
/-- One resume step of a blocked child: `Keeps` and silent events, from a kernel whose `Idle`
kernel is `Fit`. -/
theorem resume_step (fatal : FatalCalm) {tid : Tid} (other : tid ≠ pid1) {ctx last : Context}
    {v : BitVec 64} (fit : Fit T (Idle ctx.kernel)) (leaders : Procs.TaskLeaders ctx.kernel)
    (waits : Waits tid ctx.kernel) (ran : (resumeStep tid).run ctx = .ok (v, last)) :
    Keeps T ctx.kernel last.kernel ∧ Emits ctx last := by
  unfold resumeStep at ran
  have tail := Transfers.run_get_bind ran
  clear ran
  dsimp only at tail
  cases found : ctx.kernel.task? tid with
  | none => rw [found] at tail; cases tail
  | some task =>
  rw [found] at tail
  dsimp only at tail
  cases phase : task.phase with
  | blocked entry wait =>
    rw [phase] at tail
    dsimp only at tail
    by_cases selected : (ctx.kernel.current == some tid) = true
    · simp only [selected, ↓reduceIte] at tail
      cases tail
    have idle : (ctx.kernel.current == some tid) = false := by simpa using selected
    simp only [idle, Bool.false_eq_true, ↓reduceIte] at tail
    have key : ∀ {α : Type} {op : SysM α} {x : α}, MildFrom T ctx.kernel op →
        op.run ctx = .ok (x, last) → Keeps T ctx.kernel last.kernel ∧ Emits ctx last :=
      fun walk r => walk fit (Keeps.refl _) r
    rcases waits task entry wait found phase with rfl | ⟨f, b, n, d, rfl⟩
    all_goals
      apply key _ tail
      simp only [waitOperations, bind_assoc, pure_bind, ite_bind']
      repeat' first
        | (with_reducible refine MildFrom.switch ?_ ?_ ?_ (fun _ => ?_))
        | (with_reducible refine MildFrom.getAt (fun _ => ?_))
        | (with_reducible refine MildFrom.setAt ?_)
        | with_reducible exact MildFrom.readNext _
        | with_reducible exact MildFrom.task
        | (with_reducible apply MildFrom.modify_current; intro _; rfl)
        | (with_reducible apply MildAt.release; assumption)
        | (with_reducible refine MildAt.getAt ?_)
        | (with_reducible refine MildAt.seqFrom ?_ (fun _ => ?_))
        | with_reducible exact MildAt.stop _
        | (with_reducible show MildAt _ _ _ _; (try dsimp only); split)
        | (with_reducible refine MildAt.ofFrom ?_)
        | mild_step
        | apply MildFrom.branch
      all_goals first
        | exact fun _ => started_keeps found
        | exact started_current other
        | exact calm_at (Calm.ret _)
        | exact calm_at Calm.task
        | exact calm_at (interruptWrite_calm _ _)
        | exact resumeWrite_at fatal leaders found other _ _ _ _
  | user | parked _ | syscall _ | interrupted _ _ | trapped _ | starting _ _ | exiting _ | exec =>
    rw [phase] at tail; cases tail

/-! ## The retry decision -/

/-- `resumeStep` under the driver release of a completed call. -/
theorem completion_keeps (fatal : FatalCalm) {tid : Tid} (other : tid ≠ pid1) {ctx last : Context}
    {v : BitVec 64} (fit : Fit T (Idle ctx.kernel)) (leaders : Procs.TaskLeaders ctx.kernel)
    (waits : Waits tid ctx.kernel)
    (ran : (withDriverReleaseOnCompletion tid (resumeStep tid)).run ctx = .ok (v, last)) :
    Keeps T ctx.kernel last.kernel ∧ Emits ctx last := by
  unfold withDriverReleaseOnCompletion at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  cases found : ctx.kernel.task? tid with
  | none => rw [found] at ran; cases ran
  | some task =>
    rw [found] at ran
    dsimp only at ran
    obtain ⟨value, mid, stepRan, rest⟩ := run_bind_ok ran
    obtain ⟨k1, e1⟩ := resume_step fatal other fit leaders waits stepRan
    have clean : VM.NoKvm mid.kernel := (idle_keeps (T := T) mid.kernel).noKvm (idle_step fit k1).clean
    have rest := Transfers.run_get_bind rest
    split at rest
    · obtain ⟨_, c2, sweep, tail⟩ := run_bind_ok rest
      cases tail
      obtain ⟨kk, ee⟩ := sweep_run clean sweep
      exact ⟨by rw [kk]; exact k1, e1.trans (.of_eq ee)⟩
    · cases rest
      exact ⟨k1, e1⟩

/-- `Calm.growing` for a body that keeps `Keeps` and the events from a kernel with a guard `P` that
every stack growth keeps (adapted from `Calm.growing`). -/
theorem growing_guard {P : KernelData → Prop} {α : Type} {body : SysM α}
    (stable : ∀ k id start count permissions kind, P k →
      P (StackGrowth.grow k id start count permissions kind))
    (keeps : ∀ {ctx : Context} {v : α} {last : Context}, P ctx.kernel →
      body.run ctx = .ok (v, last) → Keeps T ctx.kernel last.kernel ∧ Emits ctx last)
    {ctx : Context} {v : α} {next : Context} (guard : P ctx.kernel)
    (ran : (growingStacks body).run ctx = .ok (v, next)) :
    Keeps T ctx.kernel next.kernel ∧ Emits ctx next := by
  obtain ⟨origin, hOrigin⟩ : ∃ origin, origin = ctx.kernel := ⟨_, rfl⟩
  rw [← hOrigin]
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  have start : Keeps T origin ctx.kernel ∧ P ctx.kernel := by
    subst hOrigin; exact ⟨.refl _, guard⟩
  clear hOrigin guard
  generalize ctx.kernel = state at ran start
  generalize ctx.answers = answers at ran
  clear fuelEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · exact ih _ ⟨start.1.trans (Calm.grow_frame ..).1, stable _ _ _ _ _ _ start.2⟩ _ ran
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      obtain ⟨k, e⟩ := keeps start.2 accepted
      exact ⟨start.1.trans k, e⟩
    · contradiction

theorem Waits.grow {tid : Tid} {k : KernelData} (old : Waits tid k) (id : AddressSpaceId)
    (start count : Nat) (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    Waits tid (StackGrowth.grow k id start count permissions kind) := by
  unfold StackGrowth.grow
  split <;> exact old

theorem leaders_grow {k : KernelData} (old : Procs.TaskLeaders k) (id : AddressSpaceId)
    (start count : Nat) (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    Procs.TaskLeaders (StackGrowth.grow k id start count permissions kind) := by
  unfold StackGrowth.grow
  split <;> exact old

private theorem next_of_ite {c : Prop} [Decidable c] {x : Step.Result} {u : KernelState}
    {es : List Event} (h : (if c then Step.Result.reject else x) = .next u es) : x = .next u es := by
  split at h
  · contradiction
  · exact h

/-- An accepted resume decision ran `Syscalls.resume` and installed its kernel and events (adapted
from `Resume.resume_cases`). -/
theorem resume_run {s u : KernelState} {tid : Tid} {answers : List Answer} {es : List Event}
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    ∃ result, Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) =
      .ok result ∧ u = {s with external := result.kernel} ∧ es = result.events := by
  simp only [Engine.step] at step
  split at step
  · contradiction
  have step := next_of_ite step
  have step := next_of_ite step
  cases ran : Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) with
  | error stop =>
    rw [ran] at step
    cases stop <;> contradiction
  | ok result =>
    rw [ran] at step
    simp only [Rseq.guardTransition] at step
    split at step
    · cases step
      exact ⟨result, rfl, rfl, rfl⟩
    · contradiction

theorem map_run {α β : Type} {f : α → β} {op : SysM α} {c last : Context} {v : β}
    (ran : (f <$> op).run c = .ok (v, last)) : ∃ x, op.run c = .ok (x, last) := by
  rw [StateT.run_map] at ran
  cases h : op.run c with
  | error e => rw [h] at ran; cases ran
  | ok p =>
    obtain ⟨x, m⟩ := p
    rw [h] at ran
    cases ran
    exact ⟨x, rfl⟩

/-! ## Piece H -/

/-- The wait classification of a blocked child outside `/engine` at a reached state. -/
def ChildWaits : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {tid : Tid}, Invariant installed h s w →
    tid ≠ pid1 → childExecutable s tid ≠ some 4 → Waits tid s.external

/-- `ChildWaits` from the child track of the history induction (`Invariant.sourceFacts`,
proved in the main proof). -/
theorem child_waits : ChildWaits := by
  intro h s w tid inv other gate task entry wait hit blocked
  rcases Extra.ChildTrack.childWait_of_blocked inv.sourceFacts.extra.childTrack
    inv.endpoint.refined.lifetime.domain other gate hit blocked with ⟨_, rfl⟩ | ⟨_, f, b, n, d, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨f, b, n, d, rfl⟩

/-- Piece H from the wait classification: the accepted retry of a blocked child outside
`/engine` (`pause` or a pipe write) has no socket output and keeps the NSM log. -/
theorem resume_piece_of (fatal : FatalCalm) (waitsOf : ChildWaits) : ResumePiece := by
  intro held h s u w answers es tid inv mi other gate step _pipes
  obtain ⟨r, run, rfl, rfl⟩ := resume_run step
  obtain ⟨init, found, _⟩ := mi.pid1.pid1Process.task
  have fit : Fit init.fileTable (Idle s.external) :=
    ⟨pinned_of_held found (held inv), (keeps_idle (T := init.fileTable) s.external).noKvm mi.pid1.noKvm,
      fun child t ne got => mi.childFds.toChildFdTables.own child t init ne got found,
      (by intro _ h; cases h), ⟨init, found, rfl⟩⟩
  have leaders : Procs.TaskLeaders s.external := mi.procs.choose_spec.leaders
  have waits : Waits tid s.external := waitsOf inv other gate
  unfold Syscalls.run at run
  refine quiet_of (fun ran => ?_) run
  obtain ⟨x, ran⟩ := map_run ran
  have kept := growing_guard (T := init.fileTable)
    (P := fun k => Fit init.fileTable (Idle k) ∧ Procs.TaskLeaders k ∧ Waits tid k)
    (fun k id start count permissions kind g =>
      ⟨idle_step g.1 (Calm.grow_frame k id start count permissions kind).1,
        leaders_grow g.2.1 id start count permissions kind,
        g.2.2.grow id start count permissions kind⟩)
    (fun g ran => completion_keeps fatal other g.1 g.2.1 g.2.2 ran) ⟨fit, leaders, waits⟩ ran
  exact ⟨kept.1.nsm, kept.2⟩

/-- Piece H. `DispatchCalm` and `FitAt` are not needed: the retry is not a catalog call, and the
resumed child is not selected at the decision (`Idle` carries `Fit` instead). -/
theorem resume_piece (fatal : FatalCalm) (_dispatch : DispatchCalm) (_fitAt : FitAt) :
    ResumePiece :=
  resume_piece_of fatal child_waits

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
