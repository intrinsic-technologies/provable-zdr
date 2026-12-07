import ProvableZdr.Gate.Proof.Sub.ChildFit.Calm

/-!
# Releases are silent while table `T` pins every socket

A release emits only when a socket goes away (`KernelData.releaseOutputs`, on lean-x86).
Under `Fit T`, table `T` names every socket description, so such a release finds it held and does
nothing; every other release is `VM.releasedFileResources`, which erases the description, wakes
epolls and drops unnamed pipes.

* `release_one`, `release_checked`, `release_list`: `releaseOpenFile`, `releaseOpenFileChecked` and
  `releaseOpenFilesChecked` keep `Fit` and `Keeps`, keep the selected task and emit nothing.
* `release_departed`: `releaseDeparted [task]` for a task whose descriptor table is not `T`.
-/

namespace ProvableZdr.Gate.Proof.Sub.ChildFit
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs
open scoped LinuxUserProofs.VM.FileTableOrder

variable {T : FileTableId}

/-! ## Epoll wake-ups -/

theorem Keeps.mapEpolls (k : KernelData) (g : Epoll.State → Epoll.State) :
    Keeps T k {k with openFiles := k.openFiles.mapEpolls g} :=
  .openFiles k _ (FilesKept.mapEpolls k g)

theorem Keeps.notifyPipeReaders (k : KernelData) (id : PipeId) (events : BitVec 32) :
    Keeps T k (k.notifyPipeReaders id events) := Keeps.mapEpolls k _

theorem Keeps.notifyPipeWriters (k : KernelData) (id : PipeId) (events : BitVec 32) :
    Keeps T k (k.notifyPipeWriters id events) := Keeps.mapEpolls k _

/-- A change of the pipes only. -/
theorem Keeps.dropPipes {k s : KernelData} (keeps : Keeps T k s) : Keeps T k s.dropUnopenedPipes :=
  ⟨keeps.nsm, keeps.table, keeps.files, keeps.vms, keeps.tasks, keeps.init⟩

/-! ## One release -/

/-- The final release of a description, other than a socket's last step. -/
theorem Keeps.released {k : KernelData} (clean : VM.NoKvm k) (id : OpenFileId) :
    Keeps T k (VM.releasedFileResources k id) ∧ (VM.releasedFileResources k id).current = k.current := by
  simp only [VM.releasedFileResources, VM.releaseDriver_noKvm clean id]
  have erased : Keeps T k {k with openFiles := k.openFiles.erase id} :=
    .openFiles k _ (FilesKept.erase k id)
  repeat' split
  all_goals first
    | exact ⟨erased.dropPipes, rfl⟩
    | exact ⟨((erased.trans (Keeps.notifyPipeReaders _ _ _)).trans
        (Keeps.notifyPipeWriters _ _ _)).dropPipes, rfl⟩

/-- `releaseOpenFile` under `Fit T`: nothing but the description's own resources. PID 1 holds
every socket description, so no socket goes away. -/
theorem release_pure {k : KernelData} (fit : Fit T k) (id : OpenFileId) :
    Fit T (k.releaseOpenFile id) ∧ Keeps T k (k.releaseOpenFile id) ∧
      (k.releaseOpenFile id).current = k.current ∧ (k.releaseOpenFile id).sockets = k.sockets := by
  rw [KernelData.releaseOpenFile_eq]
  by_cases held : k.openFileHeld id = true
  · simp only [held, ↓reduceIte]
    exact ⟨fit, .refl _, by first | rfl | trivial, by first | rfl | trivial⟩
  · simp only [held, ↓reduceIte, Bool.false_eq_true]
    have plain : Fit T (VM.releasedFileResources k id) ∧ Keeps T k (VM.releasedFileResources k id) ∧
        (VM.releasedFileResources k id).current = k.current ∧
        (VM.releasedFileResources k id).sockets = k.sockets := by
      obtain ⟨keeps, current⟩ := Keeps.released (T := T) fit.clean id
      exact ⟨fit.same keeps current, keeps, current, KernelData.releasedFileResources_sockets k id⟩
    cases found : k.openFiles.openFiles.get? id with
    | none =>
      simp only [found, Option.map_none]
      exact plain
    | some file =>
      simp only [found, Option.map_some]
      cases target : file.target with
      | socket sock => exact (held (fit.pinned.held found target)).elim
      | _ =>
        simp only [OpenTarget.testSocket]
        exact plain

theorem release_one {k u : KernelData} {es : List Event} {id : OpenFileId} (fit : Fit T k)
    (ran : k.releaseOpenFileE id = .ok (u, es)) :
    Fit T u ∧ Keeps T k u ∧ u.current = k.current ∧ es = [] := by
  obtain ⟨rfl, rfl⟩ := KernelData.releaseOpenFileE_ok ran
  obtain ⟨fit', keeps, current, socks⟩ := release_pure fit id
  exact ⟨fit', keeps, current, KernelData.releaseOutputs_of_sockets socks⟩

theorem release_checked {k u : KernelData} {es : List Event} {id : OpenFileId} (fit : Fit T k)
    (ran : k.releaseOpenFileCheckedE id = .ok (u, es)) :
    Fit T u ∧ Keeps T k u ∧ u.current = k.current ∧ es = [] := by
  rw [KernelData.releaseOpenFileCheckedE_eq] at ran
  split at ran
  · cases ran
  · exact release_one fit ran

/-! ## The release of a departing task -/

/-- A value that carries a kernel and the events so far. -/
class Tracked (α : Type) where
  kernel : α → KernelData
  events : α → List Event

instance : Tracked KernelData := ⟨id, fun _ => []⟩
instance : Tracked (KernelData × List Event) := ⟨Prod.fst, Prod.snd⟩
instance : Tracked (MProd KernelData (List Event)) := ⟨MProd.fst, MProd.snd⟩
instance : Tracked (MProd (List Event) KernelData) := ⟨MProd.snd, MProd.fst⟩
instance {α} [Tracked α] : Tracked (ForInStep α) :=
  ⟨fun x => match x with | .done a | .yield a => Tracked.kernel a,
   fun x => match x with | .done a | .yield a => Tracked.events a⟩

/-- From `k0`: `Fit`, `Keeps`, the same selected task, and silent events. -/
def Good (T : FileTableId) (k0 : KernelData) {α : Type} [Tracked α] (a : α) : Prop :=
  Fit T (Tracked.kernel a) ∧ Keeps T k0 (Tracked.kernel a) ∧
    (Tracked.kernel a).current = k0.current ∧ Silent (Tracked.events a)

theorem Good.frameK {k0 k u : KernelData} (good : Good T k0 k)
    (nsm : u.drivers.nsmRequests = k.drivers.nsmRequests := by rfl) (tables : u.fileTables = k.fileTables := by rfl)
    (files : u.openFiles = k.openFiles := by rfl) (vms : u.drivers.kvm.vms = k.drivers.kvm.vms := by rfl)
    (tasks : u.tasks = k.tasks := by rfl) (current : u.current = k.current := by rfl) :
    Good T k0 u := by
  obtain ⟨fit, keeps, cur, quiet⟩ := good
  have step : Keeps T k u := .of_eq nsm tables files vms tasks
  exact ⟨fit.same step current, keeps.trans step, current.trans cur, Silent.nil⟩

theorem Good.stepK {k0 k u : KernelData} (good : Good T k0 k) (keeps : Keeps T k u)
    (current : u.current = k.current) : Good T k0 u := by
  obtain ⟨fit, prior, cur, _⟩ := good
  exact ⟨fit.same keeps current, prior.trans keeps, current.trans cur, Silent.nil⟩

/-- A table other than `T` is erased, with any address space and filesystem context. -/
theorem Good.erased {k0 g u : KernelData} (good : Good T k0 g) {id : FileTableId} (other : id ≠ T)
    (tables : u.fileTables = g.fileTables.erase id := by rfl)
    (nsm : u.drivers.nsmRequests = g.drivers.nsmRequests := by rfl) (files : u.openFiles = g.openFiles := by rfl)
    (vms : u.drivers.kvm.vms = g.drivers.kvm.vms := by rfl) (tasks : u.tasks = g.tasks := by rfl)
    (current : u.current = g.current := by rfl) : Good T k0 u := by
  have keeps : Keeps T g u := by
    refine ⟨nsm, ?_, .of_eq files, vms, .of_eq tasks,
      fun t0 h => ⟨t0, by simpa only [KernelData.task?, tasks] using h⟩⟩
    simp only [KernelData.fileTable?, tables, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_erase]
    have ne : compare id T ≠ .eq := fun eq => other (Std.LawfulEqCmp.eq_of_compare eq)
    simp [ne]
  exact good.stepK keeps current

/-- The release of a departing task whose descriptor table is not `T`. -/
theorem release_departed {k u : KernelData} {task : Task} {es : List Event} (fit : Fit T k)
    (other : task.fileTable ≠ T) (ran : k.releaseDepartedE [task] = .ok (u, es)) :
    Fit T u ∧ Keeps T k u ∧ u.current = k.current ∧ Silent es := by
  obtain ⟨run, rfl⟩ := KernelData.releaseDepartedE_ok ran
  have done := KernelData.releaseDeparted_one_rec (fun g => Good T k g ∧ g.sockets = k.sockets)
    ⟨⟨fit, .refl k, rfl, Silent.nil⟩, rfl⟩
    (fun g sp ft fs h _ tables _ => by
      rcases tables with rfl | rfl
      · exact ⟨h.1.frameK, h.2⟩
      · exact ⟨h.1.erased other, h.2⟩)
    (fun g id h => by
      obtain ⟨-, keeps, current, socks⟩ := release_pure h.1.1 id
      exact ⟨h.1.stepK keeps current, socks.trans h.2⟩)
    (fun g t h => ⟨h.1.frameK, h.2⟩)
    (fun g pages h => ⟨h.1.frameK, h.2⟩) run
  obtain ⟨⟨fit', keeps, current, -⟩, socks⟩ := done
  refine ⟨fit', keeps, current, ?_⟩
  rw [KernelData.releaseOutputs_of_sockets socks]
  exact Silent.nil

end ProvableZdr.Gate.Proof.Sub.ChildFit
