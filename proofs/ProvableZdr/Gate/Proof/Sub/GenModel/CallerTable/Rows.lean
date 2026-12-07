import ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable.Kept

/-! # Kernel functions that edit task rows

The functions of the exit path and of signal delivery that change task rows without moving a task
to another descriptor table or group and without starting an exit: the wake of a signal's target,
the retargeting of shared signals, the wake of futex waiters, the reaping of a process and the
notification of a parent. Each is an `Edits`. -/

namespace ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Files
open ProvableZdr.Gate.Proof

namespace Edits

/-- A map over the task rows that keeps `RowSame`. -/
theorem of_map {k u : KernelData} (f : Tid → Task → Task) (same : ∀ i t, RowSame t (f i t))
    (tasks : u.tasks = k.tasks.map f) (tables : u.fileTables = k.fileTables := by rfl)
    (current : u.current = k.current := by rfl) : Edits k u := by
  refine ⟨?_, ?_, tables, current⟩
  · intro tid new got
    simp only [KernelData.task?, tasks, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_map] at got
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp got
    exact ⟨old, by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using was,
      same tid old⟩
  · intro h
    simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] at h
    simpa only [KernelData.task?, tasks, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map,
      Option.isSome_map] using h

/-- A reaped process leaves the task rows, up to the wait of a task for that process. -/
theorem reapProcess (k : KernelData) (pid : ProcessId) : Edits k (k.reapProcess pid) := by
  refine of_map _ (fun i t => ?_) rfl
  split
  · split
    · exact ⟨rfl, rfl, fun _ => rfl⟩
    · exact .refl t
  · exact .refl t

/-- A task is marked for a shared signal. -/
theorem wake (k : KernelData) (tid : Tid) :
    Edits k (k.modifyTask tid fun task => { task with sharedSignalWake := true }) :=
  Edits.modifyTask k tid _ (fun _ => ⟨rfl, rfl, fun h => h⟩)

end Edits

/-! ## The leaf closer -/

/-- A lemma that closes `Edits k u` for one kernel function; extended as the lemmas are proved. -/
syntax "edits_lemma" : tactic
macro_rules | `(tactic| edits_lemma) => `(tactic| with_reducible exact Edits.refl _)
macro_rules | `(tactic| edits_lemma) => `(tactic| with_reducible exact Edits.reapProcess _ _)
macro_rules | `(tactic| edits_lemma) => `(tactic| with_reducible exact Edits.wake _ _)

/-- The closers for `Edits k u`. -/
macro "edits_base" : tactic => `(tactic| first
  | edits_lemma
  | ctktrans
  | (refine Edits.of_same (Same.of_fields ?_ ?_ ?_) <;> (same_eq; done)))

/-- Close `Edits k u` by unfolding the update. -/
macro "edits_leaf" : tactic => `(tactic| repeat' ((try dsimp only) <;> first
  | edits_base
  | split
  | ctunfold))

namespace Edits

/-- The wake of the target of a group signal. -/
theorem wakeForSignal (k : KernelData) (pid : ProcessId) (suggested : Tid) (signal : Nat) :
    Edits k (k.wakeForSignal pid suggested signal).1 := by
  unfold KernelData.wakeForSignal
  dsimp only [Id.run, bind, pure]
  edits_leaf

end Edits

macro_rules
  | `(tactic| edits_lemma) => `(tactic| with_reducible exact Edits.wakeForSignal _ _ _ _)

namespace Edits

/-- The decision whether an exit notifies the parent, with the reaping of an ignored child. -/
theorem prepared {k u : KernelData} {pid : ProcessId} {queue : Bool}
    (ran : k.prepareParentNotification pid = .ok (u, queue)) : Edits k u := by
  unfold KernelData.prepareParentNotification at ran
  dsimp only [pure, bind, Except.bind] at ran
  repeat' first
    | contradiction
    | (cases ran
       first
        | exact .refl _
        | exact .of_same .of_fields
        | (split <;> first | exact .refl _ | exact Edits.reapProcess _ _))
    | split at ran

/-- The publication of a group's exit. -/
theorem finished {k u : KernelData} {pid : ProcessId} {status notify : ExitStatus}
    {events : List Event} (ran : k.finishProcess pid status notify = .ok (u, events)) :
    Edits k u := by
  unfold KernelData.finishProcess at ran
  dsimp only [pure, bind, Except.bind] at ran
  split at ran <;> try contradiction
  rename_i result run
  obtain ⟨v, queue⟩ := result
  have first : Edits k (k.modifyProcess pid fun p =>
      { p with groupExit := some status, leaderExitStatus := some notify }) := .of_same .of_fields
  have second := prepared run
  cases queue <;> cases ran
  · exact first.trans second
  · exact (first.trans second).trans (.of_same .of_fields)

/-- The `SIGCHLD` of an exit, queued for the parent. -/
theorem queued {k u : KernelData} {pid : ProcessId} {allocated : Bool}
    {answers rest : List Syscalls.Answer}
    (ran : k.queueParentNotification pid allocated answers = some (u, rest)) : Edits k u := by
  refine Walk.OptP.elim (P := fun x => Edits k x.1) ran ?_
  unfold KernelData.queueParentNotification
  repeat' first
    | ctowalk
    | split
    | ((with_reducible show Edits _ _); edits_leaf; done)

private theorem id_loop {P : KernelData → Prop} {α : Type}
    (items : List α) (start : BitVec 64 × KernelData)
    (body : α → BitVec 64 × KernelData → Id (ForInStep (BitVec 64 × KernelData)))
    (init : P start.2)
    (each : ∀ x p, P p.2 →
      match body x p with
      | .done k | .yield k => P k.2) :
    P (forIn items start body).2 := by
  induction items generalizing start with
  | nil => exact init
  | cons x xs ih =>
    rw [List.forIn_cons]
    have next := each x start init
    cases tag : body x start with
    | done v => rw [tag] at next; exact next
    | yield v => rw [tag] at next; exact ih _ next

/-- Shared signals retargeted from a thread that blocks them or leaves. -/
theorem retargetSignals (k : KernelData) (tid : Tid) (t : Task) (mask : BitVec 64) :
    Edits k (k.retargetSignals tid t mask) := by
  unfold KernelData.retargetSignals
  dsimp only [Id.run, bind, pure]
  split
  · exact .refl _
  · apply id_loop (P := Edits k)
    · exact .refl _
    · intro x p kept
      obtain ⟨id, other⟩ := x
      obtain ⟨bits, kernel⟩ := p
      dsimp only
      by_cases noBits : (bits == 0) = true <;>
        simp only [noBits, ite_true, ite_false, Bool.false_eq_true] <;>
        first | exact kept |
        (by_cases wakes : (other.exitWork.isNone && bits &&& ~~~other.blockedSignals != 0) = true <;>
          simp only [wakes, ite_true, ite_false, Bool.false_eq_true] <;>
          first | exact kept | exact kept.trans (Edits.wake _ _))

/-- A woken futex waiter is parked on its completed call. -/
theorem wakeWaiter (k : KernelData) (tid : Tid) :
    Edits k ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k tid) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.wakeWaiter))))
  refine Edits.modifyTask k tid _ (fun t => ?_)
  split
  · exact ⟨rfl, rfl, fun _ => rfl⟩
  · exact .refl t

theorem wakeWaiters (k : KernelData) (tids : List Tid) : Edits k (tids.foldl
    (privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k) := by
  apply List.foldlRecOn (motive := Edits k) _ _ (.refl _)
  exact fun state prev tid _ => prev.trans (wakeWaiter state tid)

end Edits

macro_rules
  | `(tactic| edits_lemma) => `(tactic| with_reducible exact Edits.retargetSignals _ _ _ _)
macro_rules
  | `(tactic| edits_lemma) => `(tactic| with_reducible exact Edits.wakeWaiters _ _)

end ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable
