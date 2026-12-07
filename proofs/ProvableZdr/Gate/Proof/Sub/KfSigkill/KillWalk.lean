import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillDeliver
import ProvableZdr.Gate.Proof.Sub.KfSigkill.PubWalk

/-! # Walking a reply for `KillKeep` (`KillAt`)

`KillAt base t k`: from the reply's source kernel `base` to `k`, `KillKeep base k t` holds, and `t`'s
row is in shape (`KillRow`): its task leads its group, does not block SIGKILL, and while it has no
exit work its group has no leader status. The row is what the delivery at the end of the reply needs
(`KillUnblocked`), and what lets a reap or a group update elsewhere leave `t` alone.

A kernel update keeps `KillAt` when it is a `RowFrame` for `t`: `t`'s task keeps its group and mask,
and while it has no exit work it keeps its signal view and so does its group. Every `SetterFrame` is
one, and so is any update of other tasks and other groups. Once `t` has exit work, its group may
change freely (`Marked` asks nothing of an exiting task). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk

/-- `t`'s task, if any, leads its group and does not block SIGKILL; while it has no exit work, its
group has no leader status. -/
def KillRow (k : KernelData) (t : Tid) : Prop :=
  ∀ x, k.task? t = some x → x.process = t.toProcessId ∧
    Signal.member x.blockedSignals Signal.SIGKILL = false ∧
    (x.exitWork = none → ∀ p, k.process? t.toProcessId = some p → p.leaderExitStatus = none)

/-- The fields of `t`'s task that `Marked` reads, across `k → u`: a task with no exit work at `u`
had none at `k`, and its shared-signal wake did not drop. -/
def TaskStep (y x : Task) : Prop :=
  x.process = y.process ∧ x.blockedSignals = y.blockedSignals ∧
    (x.exitWork = none → y.exitWork = none ∧ (y.sharedSignalWake = true → x.sharedSignalWake = true))

theorem TaskStep.refl (x : Task) : TaskStep x x := ⟨rfl, rfl, fun h => ⟨h, id⟩⟩

theorem TaskStep.trans {z y x : Task} (a : TaskStep z y) (b : TaskStep y x) : TaskStep z x :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, fun live => by
    obtain ⟨yl, wk⟩ := b.2.2 live
    obtain ⟨zl, wk'⟩ := a.2.2 yl
    exact ⟨zl, fun w => wk (wk' w)⟩⟩

theorem TaskStep.of_view {y x : Task} (v : taskSignalView x = taskSignalView y) : TaskStep y x := by
  have work : x.exitWork = y.exitWork := congrArg (fun v => v.2.1) v
  have wake : x.sharedSignalWake = y.sharedSignalWake := congrArg (fun v => v.2.2.2.1) v
  exact ⟨congrArg (fun v => v.1) v, congrArg (fun v => v.2.2.2.2) v,
    fun h => ⟨work ▸ h, fun w => wake.trans w⟩⟩

/-- Across `k → u`, `t`'s task changes only as `TaskStep` allows, and while it has no exit work at
`u` its group keeps its signal view. -/
structure RowFrame (k u : KernelData) (t : Tid) : Prop where
  task : ∀ x, u.task? t = some x → ∃ y, k.task? t = some y ∧ TaskStep y x
  group : ∀ x, u.task? t = some x → x.exitWork = none →
    (u.process? t.toProcessId).map processSignalView = (k.process? t.toProcessId).map processSignalView

/-- The reply walk's predicate: `KillKeep` from the source, and `t`'s row. -/
structure KillAt (base : KernelData) (t : Tid) (k : KernelData) : Prop where
  keep : KillKeep base k t
  row : KillRow k t

theorem groupExitOf_of_views {k u : KernelData} {t : Tid}
    (same : (u.process? t.toProcessId).map processSignalView =
      (k.process? t.toProcessId).map processSignalView) : groupExitOf u t = groupExitOf k t := by
  unfold groupExitOf
  cases hu : u.process? t.toProcessId <;> cases hk : k.process? t.toProcessId <;> simp_all
  rename_i a b
  exact congrArg (fun v => v.2.1) same

namespace RowFrame

theorem keep {k u : KernelData} {t : Tid} (row : KillRow k t) (fr : RowFrame k u t) : KillKeep k u t where
  marked old := by
    intro x found live
    obtain ⟨y, was, pr, _, step⟩ := fr.task x found
    obtain ⟨yl, wk⟩ := step live
    obtain ⟨w, p, at_, i, mem, kill⟩ := old y was yl
    refine ⟨wk w, ?_⟩
    have lead : y.process = t.toProcessId := (row y was).1
    rw [lead] at at_
    have g := fr.group x found live
    rw [at_] at g
    cases now : u.process? t.toProcessId with
    | none => rw [now] at g; cases g
    | some q =>
      rw [now] at g
      have qv : processSignalView q = processSignalView p := Option.some.inj g
      have queue : q.sharedPending = p.sharedPending := congrArg (fun v => v.1) qv
      exact ⟨q, by rw [pr, lead]; exact now, i, queue ▸ mem, kill⟩
  commit before after := by
    intro x found live
    rw [groupExitOf_of_views (fr.group x found live), before] at after
    cases after

theorem row {k u : KernelData} {t : Tid} (row : KillRow k t) (fr : RowFrame k u t) : KillRow u t := by
  intro x found
  obtain ⟨y, was, pr, bl, step⟩ := fr.task x found
  obtain ⟨p1, b1, l1⟩ := row y was
  refine ⟨pr.trans p1, bl ▸ b1, fun live p hp => ?_⟩
  have g := fr.group x found live
  rw [hp] at g
  cases hk : k.process? t.toProcessId with
  | none => rw [hk] at g; cases g
  | some q =>
    rw [hk] at g
    have qv : processSignalView p = processSignalView q := Option.some.inj g
    have leader : p.leaderExitStatus = q.leaderExitStatus := congrArg (fun v => v.2.2) qv
    rw [leader]
    exact l1 (step live).1 q hk

theorem refl (k : KernelData) (t : Tid) : RowFrame k k t :=
  ⟨fun x found => ⟨x, found, .refl x⟩, fun _ _ _ => rfl⟩

theorem trans {k m u : KernelData} {t : Tid} (a : RowFrame k m t) (b : RowFrame m u t) :
    RowFrame k u t where
  task x found := by
    obtain ⟨y, was, s1⟩ := b.task x found
    obtain ⟨z, wz, s2⟩ := a.task y was
    exact ⟨z, wz, s2.trans s1⟩
  group x found live := by
    obtain ⟨y, was, s1⟩ := b.task x found
    exact (b.group x found live).trans (a.group y was (s1.2.2 live).1)

theorem of_setter {k u : KernelData} {t : Tid} (fr : SetterFrame k u) : RowFrame k u t where
  task x found := by
    have same := fr.tasks t
    rw [found] at same
    cases prev : k.task? t with
    | none => rw [prev] at same; cases same
    | some y =>
      rw [prev] at same
      exact ⟨y, rfl, .of_view (Option.some.inj same)⟩
  group _ _ _ := fr.processes t.toProcessId

theorem of_tables {k u : KernelData} {t : Tid} (tasks : u.tasks = k.tasks)
    (procs : u.processes = k.processes) : RowFrame k u t :=
  of_setter (SetterFrame.of_tables tasks procs)

theorem setTask {k : KernelData} {t q : Tid} {old : Task} (new : Task) (found : k.task? q = some old)
    (step : TaskStep old new) : RowFrame k (k.setTask q new) t where
  task x hit := by
    rw [LinuxUserProofs.task?_setTask] at hit
    split at hit
    · rename_i eq
      subst eq
      cases hit
      exact ⟨old, found, step⟩
    · exact ⟨x, hit, .refl x⟩
  group _ _ _ := rfl

theorem modifyTask {k : KernelData} {t : Tid} (q : Tid) (f : Task → Task) (step : ∀ x, TaskStep x (f x)) :
    RowFrame k (k.modifyTask q f) t where
  task x hit := by
    rw [task?_modifyTask] at hit
    split at hit
    · rename_i eq
      subst eq
      obtain ⟨y, was, rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ⟨y, was, step y⟩
    · exact ⟨x, hit, .refl x⟩
  group _ _ _ := rfl

/-- A group update that keeps every group's signal view. -/
theorem modifyProcess_view {k : KernelData} {t : Tid} (pid : ProcessId) (f : Process → Process)
    (view : ∀ p, processSignalView (f p) = processSignalView p) : RowFrame k (k.modifyProcess pid f) t := by
  refine of_setter ⟨fun _ => rfl, fun q => ?_⟩
  rw [Procs.process?_modifyProcess]
  split
  · rename_i eq
    subst eq
    cases k.process? pid <;> simp [view]
  · rfl

end RowFrame

namespace KillAt

theorem initial {s : KernelState} (mi : MachineInv s) (t : Tid) : KillAt s.external t s.external := by
  refine ⟨KillKeep.refl _ _, ?_⟩
  intro x found
  obtain ⟨_, facts⟩ := mi.procs
  refine ⟨facts.leaders t x found, mi.masks.1 t x found, fun _ p hp => ?_⟩
  have lead := facts.leaders t x found
  exact (Frame.Publication.Rows.initial mi).live t x p found (lead ▸ hp)

theorem frame {base k u : KernelData} {t : Tid} (h : KillAt base t k) (fr : RowFrame k u t) :
    KillAt base t u :=
  ⟨h.keep.trans (fr.keep h.row), fr.row h.row⟩

theorem setter {base k u : KernelData} {t : Tid} (h : KillAt base t k) (fr : SetterFrame k u) :
    KillAt base t u := h.frame (.of_setter fr)

theorem tables {base k u : KernelData} {t : Tid} (h : KillAt base t k) (tasks : u.tasks = k.tasks)
    (procs : u.processes = k.processes) : KillAt base t u := h.frame (.of_tables tasks procs)

/-- A task replaced by one with the same signal view. -/
theorem set {base k : KernelData} {t q : Tid} {old : Task} (h : KillAt base t k)
    (found : k.task? q = some old) (new : Task) (view : taskSignalView new = taskSignalView old) :
    KillAt base t (k.setTask q new) :=
  h.frame (.setTask new found (.of_view view))

/-- The delivery premise on `t`'s mask. -/
theorem unblocked {base k : KernelData} {t : Tid} (h : KillAt base t k) : KillUnblocked k t :=
  fun x found => (h.row x found).2.1

end KillAt

/-! ## Handler walks -/

private theorem processId_eq_of_compare {a b : ProcessId} (eq : compare a b = .eq) : a = b := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  simp only [Ord.compare, instOrdProcessId.ord, Ordering.then_eq] at eq
  exact congrArg ProcessId.mk (Std.LawfulEqCmp.eq_of_compare (cmp := compare) eq)

theorem reap_process_ne (k : KernelData) {pid q : ProcessId} (ne : pid ≠ q) :
    (k.reapProcess pid).process? q = k.process? q := by
  simp only [KernelData.reapProcess, KernelData.process?, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_erase]
  split
  · rename_i h
    exact absurd (processId_eq_of_compare h) ne
  · rfl

/-- `wait4`'s reap of a zombie group, with the reaper's usage update: the zombie has a leader
status, so it is not the group of a live `t`. -/
theorem RowFrame.reap {k : KernelData} {t : Tid} (row : KillRow k t) {pid : ProcessId} {g : Process}
    (found : k.process? pid = some g) (exited : g.exitStatus.isSome = true) (owner : ProcessId)
    (account : ResourceUsage) :
    RowFrame k ((k.reapProcess pid).modifyProcess owner
      (fun p => {p with reapedUsage := p.reapedUsage.add account})) t where
  task x hit := by
    have eq := reap_task_signalView k pid t
    change (k.reapProcess pid).task? t = some x at hit
    rw [hit] at eq
    cases prev : k.task? t with
    | none => rw [prev] at eq; cases eq
    | some y =>
      rw [prev] at eq
      exact ⟨y, rfl, .of_view (Option.some.inj eq)⟩
  group x hit live := by
    have eq := reap_task_signalView k pid t
    change (k.reapProcess pid).task? t = some x at hit
    rw [hit] at eq
    cases prev : k.task? t with
    | none => rw [prev] at eq; cases eq
    | some y =>
      rw [prev] at eq
      have v : taskSignalView x = taskSignalView y := Option.some.inj eq
      have work : x.exitWork = y.exitWork := congrArg (fun v => v.2.1) v
      have leader := (row y prev).2.2 (work ▸ live)
      have ne : pid ≠ t.toProcessId := by
        intro same
        subst same
        have none_ := leader g found
        have bad := (Procs.exit_isNone g).trans (Option.isNone_iff_eq_none.mpr none_)
        rw [Option.isNone_iff_eq_none] at bad
        rw [bad] at exited
        cases exited
      have reaped : ((k.reapProcess pid).process? t.toProcessId) = k.process? t.toProcessId :=
        reap_process_ne k ne
      rw [Procs.process?_modifyProcess]
      split
      · rename_i same
        rw [same, reaped, Option.map_map]
        rfl
      · rw [reaped]

/-- `op` keeps `KillAt base t`. -/
abbrev KWalk (base : KernelData) (t : Tid) {α : Type} (op : SysM α) :=
  Files.WriteActions.KernelKeeps (KillAt base t) op

namespace KWalk

theorem read {base : KernelData} {t : Tid} {α : Type} {op : SysM α} (reads : Reads op) :
    KWalk base t op :=
  fun h ran => reads ran ▸ h

theorem grow {base k : KernelData} {t : Tid} (h : KillAt base t k) (id start count perm kind) :
    KillAt base t (StackGrowth.grow k id start count perm kind) := by
  unfold StackGrowth.grow; split <;> exact h.tables rfl rfl

theorem memory {base k u : KernelData} {t : Tid} (h : KillAt base t k) (frame : Procs.MemoryFrame k u) :
    KillAt base t u := by
  cases frame; exact h.tables rfl rfl

theorem dispatch {base k : KernelData} {t : Tid} {nr raw answers cpu r handler} (_old : KillAt base t k)
    (which : catalog.lookup nr = some handler)
    (body : ∀ {last out}, (handler raw).run {kernel := k, answers, cpu} = .ok (out,last) →
      KillAt base t last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : KillAt base t r.kernel :=
  (dispatch_rel (R := KillAt base t) (post := fun _ => True) which (fun run => ⟨body run, trivial⟩)
    (fun m q => m.tables q.tasks q.processes) ran).1

theorem returning {base k : KernelData} {t : Tid} {nr raw answers cpu r} (old : KillAt base t k)
    (op : RawArguments → SysM (BitVec 64)) (which : catalog.lookup nr = some (Handler.returning op))
    (body : ∀ {last out}, (op raw).run {kernel := k, answers, cpu} = .ok (out,last) →
      KillAt base t last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : KillAt base t r.kernel := by
  apply dispatch old which _ ran
  intro last out run
  obtain ⟨_, accepted, _⟩ := returning_run run
  exact body accepted

theorem growing {base : KernelData} {t : Tid} {α : Type} {op : SysM α} (body : KWalk base t op) :
    KWalk base t (growingStacks op) :=
  fun m run => Contracts.Sink.growing_stacks_preserves op (KillAt base t) (KillAt base t)
    (fun _ _ _ old r => body old r) (fun _ a b c d e old => grow old a b c d e) m run

theorem currentTask {base : KernelData} {t : Tid} (f : Task → Task)
    (view : ∀ x, taskSignalView (f x) = taskSignalView x) : KWalk base t (modifyCurrentTask f) := by
  intro c last out m ran
  obtain ⟨tid,x,_,row,eq⟩ := run_modifyCurrentTask ran
  rw [eq]; exact m.set row _ (view x)

theorem block {base : KernelData} {t : Tid} (reason : Wait) : KWalk base t (Syscalls.block reason) := by
  intro c last out h ran
  obtain ⟨_, tid, x, e, _, found, phase, eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]
  exact h.set found _ (by simp [taskSignalView, Task.exitWork, phase])

theorem process {base : KernelData} {t : Tid} (pid : ProcessId) (f : Process → Process)
    (same : ∀ p, processSignalView (f p) = processSignalView p) :
    KWalk base t (modifyKernel fun k => k.modifyProcess pid f) := by
  rintro c _ _ m ⟨⟩
  exact m.frame (.modifyProcess_view pid f same)

theorem mapped {base : KernelData} {t : Tid} {α β : Type} (f : α → β) {a : SysM α} (h : KWalk base t a) :
    KWalk base t (f <$> a) := by
  intro c last v m ran
  rw [StateT.run_map] at ran
  cases r : a.run c with
  | error err => rw [r] at ran; cases ran
  | ok pair => obtain ⟨x,mid⟩ := pair; rw [r] at ran; cases ran; exact h m r

theorem loop {base : KernelData} {t : Tid} {α β : Type} (xs : List α) (z : β)
    (f : α → β → SysM (ForInStep β)) (each : ∀ x a, KWalk base t (f x a)) : KWalk base t (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Files.WriteActions.KernelKeeps.ret (base := KillAt base t) z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (base := KillAt base t) (each x z)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _

theorem range {base : KernelData} {t : Tid} {β : Type} (r : Std.Legacy.Range) (z : β)
    (f : Nat → β → SysM (ForInStep β)) (each : ∀ i a, KWalk base t (f i a)) : KWalk base t (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact loop _ z f each

/-- `wait4`'s scan (`Procs.WaitCall.scan`): unchanged, parked, or a reap of a zombie child. -/
theorem wait {base : KernelData} {t : Tid} (target : WaitTarget) (address usage : BitVec 64) (nohang : Bool) :
    KWalk base t ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait)
      target address usage nohang) := by
  intro c last out prior ran
  cases Procs.WaitCall.scan ran with
  | unchanged v same => exact same ▸ prior
  | parked blockRun => exact block _ prior blockRun
  | reaped v caller pid g account _ found _ exited copies =>
    exact memory (prior.frame (RowFrame.reap prior.row found exited caller.process account)) copies

end KWalk

/-- The structural steps of a handler walk for `KWalk`. -/
macro "kill_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact ProvableZdr.Gate.Proof.KfSigkill.KWalk.read Walk.Reads.getState
  | with_reducible exact ProvableZdr.Gate.Proof.KfSigkill.KWalk.read Walk.Reads.task
  | with_reducible exact ProvableZdr.Gate.Proof.KfSigkill.KWalk.read Walk.Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine ProvableZdr.Gate.Proof.KfSigkill.KWalk.loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine ProvableZdr.Gate.Proof.KfSigkill.KWalk.range _ _ _ (fun _ _ => ?_)
  | split)

namespace KWalk

theorem setTidAddress {base : KernelData} {t : Tid} (a : BitVec 64) : KWalk base t (SetTidAddress.execute a) := by
  have current : KWalk base t getCurrent := by
    intro c l v m r
    obtain ⟨rfl,_⟩ := run_getCurrent r
    exact m
  unfold SetTidAddress.execute
  repeat' first
    | with_reducible exact current
    | with_reducible exact currentTask _ (fun _ => rfl)
    | kill_walk

theorem waitCall {base : KernelData} {t : Tid} (raw : RawArguments) : KWalk base t (Wait4.execute raw) := by
  unfold Wait4.execute
  repeat' first | with_reducible exact wait .. | kill_walk

end KWalk

end ProvableZdr.Gate.Proof.KfSigkill
