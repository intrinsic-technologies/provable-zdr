import ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable.Same
import ProvableZdr.Gate.Proof.Machine.ChildInstall

/-! # PID 1's descriptor table and row across another task's handler

`Kept T G k u` is the frame a handler run for another task keeps of PID 1, whose descriptor table
is `T` and whose thread group is `G`. From a kernel where PID 1 is not the selected task and no
other task uses `T` or belongs to `G` (`Apart T G k`), the kernel `u` is again of that kind, the
table at `T` is the one of `k`, and PID 1's row is still there. `Apart` fixes the row's table and
group and says it is not exiting, so the row keeps its descriptor table and its hold on resources.

Three kinds of kernel update keep it:

* `Same`: an update outside the tasks, the descriptor tables and the selection;
* `Edits`: an update of task rows that keeps each row's table, group and liveness;
* an update that needs the walk state: a write to another descriptor table, a new row for another
  task, the selection of another task.

`ctwalk` proves `Walk.From (Kept T G) origin op` for a handler `op`; `kept_leaf` closes its leaves,
and the rules `From.current` and `From.task` hand the walk what `Apart` says of the selected task:
it is not PID 1, its table is not `T` and its group is not `G`. -/

namespace ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Files
open ProvableZdr.Gate.Proof

/-! ## Task rows -/

/-- What a walk keeps of a task row: its descriptor table, its group, and that it is not exiting. -/
structure RowSame (old new : Task) : Prop where
  table : new.fileTable = old.fileTable
  group : new.process = old.process
  alive : old.exitWork = none → new.exitWork = none

theorem RowSame.refl (t : Task) : RowSame t t := ⟨rfl, rfl, id⟩

theorem RowSame.trans {a b c : Task} (ab : RowSame a b) (bc : RowSame b c) : RowSame a c :=
  ⟨bc.table.trans ab.table, bc.group.trans ab.group, fun h => bc.alive (ab.alive h)⟩

/-- An update of task rows: no new row, each row keeps `RowSame`, PID 1's row stays, and the
descriptor tables and the selection are as they were. -/
structure Edits (k u : KernelData) : Prop where
  rows : ∀ tid new, u.task? tid = some new → ∃ old, k.task? tid = some old ∧ RowSame old new
  init : (k.task? pid1).isSome = true → (u.task? pid1).isSome = true
  tables : u.fileTables = k.fileTables
  current : u.current = k.current

namespace Edits

theorem refl (k : KernelData) : Edits k k :=
  ⟨fun _ t got => ⟨t, got, .refl t⟩, id, rfl, rfl⟩

theorem trans {a b c : KernelData} (ab : Edits a b) (bc : Edits b c) : Edits a c := by
  refine ⟨?_, fun h => bc.init (ab.init h), bc.tables.trans ab.tables, bc.current.trans ab.current⟩
  intro tid new got
  obtain ⟨mid, was, s2⟩ := bc.rows tid new got
  obtain ⟨old, origin, s1⟩ := ab.rows tid mid was
  exact ⟨old, origin, s1.trans s2⟩

theorem of_same {k u : KernelData} (s : Same k u) : Edits k u :=
  ⟨fun _ t got => ⟨t, by simpa only [KernelData.task?, s.tasks] using got, .refl t⟩,
    fun h => by simpa only [KernelData.task?, s.tasks] using h, s.tables, s.current⟩

/-- Replace a row by one that keeps `RowSame`. -/
theorem setTask {k : KernelData} {tid : Tid} {old : Task} (new : Task)
    (found : k.task? tid = some old) (same : RowSame old new) : Edits k (k.setTask tid new) := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro id t got
    rw [task?_setTask] at got
    split at got
    · subst id; cases got; exact ⟨old, found, same⟩
    · exact ⟨t, got, .refl t⟩
  · intro h
    rw [task?_setTask]
    split <;> first | rfl | exact h

theorem modifyTask (k : KernelData) (tid : Tid) (f : Task → Task) (same : ∀ t, RowSame t (f t)) :
    Edits k (k.modifyTask tid f) := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro id t got
    rw [task?_modifyTask] at got
    split at got
    · subst id
      obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp got
      exact ⟨old, was, same old⟩
    · exact ⟨t, got, .refl t⟩
  · intro h
    rw [task?_modifyTask]
    split
    · rename_i eq; subst eq; simpa only [Option.isSome_map] using h
    · exact h

end Edits

instance : Pre Edits := ⟨Edits.refl, fun ab bc => ab.trans bc⟩

/-! ## The walk state and the frame -/

/-- PID 1 is not the selected task; its row has descriptor table `T` and group `G` and is not
exiting; no other task uses `T` or belongs to `G`; and `T` exists. -/
structure Apart (T : FileTableId) (G : ProcessId) (k : KernelData) : Prop where
  away : k.current ≠ some pid1
  init : ∀ t, k.task? pid1 = some t → t.fileTable = T ∧ t.process = G ∧ t.exitWork = none
  others : ∀ tid t, tid ≠ pid1 → k.task? tid = some t → t.fileTable ≠ T ∧ t.process ≠ G
  held : (k.fileTable? T).isSome = true

/-- `u` is again `Apart`, with the table `T` of `k` and with PID 1's row if `k` has it. -/
structure Frame (T : FileTableId) (G : ProcessId) (k u : KernelData) : Prop where
  apart : Apart T G u
  table : u.fileTable? T = k.fileTable? T
  init : (k.task? pid1).isSome = true → (u.task? pid1).isSome = true

/-- From an `Apart` kernel, `Frame`. -/
def Kept (T : FileTableId) (G : ProcessId) (k u : KernelData) : Prop := Apart T G k → Frame T G k u

variable {T : FileTableId} {G : ProcessId}

namespace Kept

theorem refl (k : KernelData) : Kept T G k k := fun ap => ⟨ap, rfl, id⟩

theorem trans {a b c : KernelData} (ab : Kept T G a b) (bc : Kept T G b c) : Kept T G a c :=
  fun ap =>
    have f1 := ab ap
    have f2 := bc f1.apart
    ⟨f2.apart, f2.table.trans f1.table, fun h => f2.init (f1.init h)⟩

theorem of_edits {k u : KernelData} (e : Edits k u) : Kept T G k u := by
  intro ap
  refine ⟨⟨by rw [e.current]; exact ap.away, ?_, ?_, ?_⟩, ?_, e.init⟩
  · intro t got
    obtain ⟨old, was, same⟩ := e.rows pid1 t got
    obtain ⟨a, b, c⟩ := ap.init old was
    exact ⟨same.table.trans a, same.group.trans b, same.alive c⟩
  · intro tid t ne got
    obtain ⟨old, was, same⟩ := e.rows tid t got
    obtain ⟨a, b⟩ := ap.others tid old ne was
    exact ⟨by rw [same.table]; exact a, by rw [same.group]; exact b⟩
  · simpa only [KernelData.fileTable?, e.tables] using ap.held
  · simp only [KernelData.fileTable?, e.tables]

theorem of_same {k u : KernelData} (s : Same k u) : Kept T G k u := of_edits (.of_same s)

/-- A write to another descriptor table. -/
theorem table_other {k : KernelData} {tab : FileTableId} (ne : tab ≠ T) (f : FileTable → FileTable) :
    Kept T G k (k.modifyFileTable tab f) := by
  intro ap
  have look : (k.modifyFileTable tab f).fileTable? T = k.fileTable? T := by
    simp only [fileTable?_modifyFileTable, Ne.symm ne, ↓reduceIte]
  exact ⟨⟨ap.away, ap.init, ap.others, look ▸ ap.held⟩, look, fun h => h⟩

/-- A descriptor installed in another table. -/
theorem install_other {k : KernelData} {tab : FileTableId} (ne : tab ≠ T) (fd : DescriptorNumber)
    (file : OpenFile) (flag : Bool) : Kept T G k (k.installOpenFile tab fd file flag) := by
  intro ap
  have look : (k.installOpenFile tab fd file flag).fileTable? T = k.fileTable? T := by
    change (k.modifyFileTable tab _).fileTable? T = _
    simp only [fileTable?_modifyFileTable, Ne.symm ne, ↓reduceIte]
  exact ⟨⟨ap.away, ap.init, ap.others, look ▸ ap.held⟩, look, fun h => h⟩

/-- No task is selected. -/
theorem uncurrent (k : KernelData) : Kept T G k { k with current := none } :=
  fun ap => ⟨⟨nofun, ap.init, ap.others, ap.held⟩, rfl, id⟩

/-- Another task is selected. -/
theorem select (k : KernelData) {tid : Tid} (ne : tid ≠ pid1) :
    Kept T G k { k with current := some tid } :=
  fun ap => ⟨⟨fun h => ne (Option.some.inj h), ap.init, ap.others, ap.held⟩, rfl, id⟩

/-- A new row for another task, outside `T` and `G`. -/
theorem setTask_other {k : KernelData} {tid : Tid} (ne : tid ≠ pid1) (new : Task)
    (tab : new.fileTable ≠ T) (grp : new.process ≠ G) : Kept T G k (k.setTask tid new) := by
  intro ap
  refine ⟨⟨ap.away, ?_, ?_, ap.held⟩, rfl, ?_⟩
  · intro t got
    simp only [task?_setTask, ne, ↓reduceIte] at got
    exact ap.init t got
  · intro other t nid got
    rw [task?_setTask] at got
    split at got
    · cases got; exact ⟨tab, grp⟩
    · exact ap.others other t nid got
  · intro h
    simp only [task?_setTask, ne, ↓reduceIte]
    exact h

end Kept

instance : Pre (Kept T G) := ⟨Kept.refl, fun ab bc => ab.trans bc⟩

/-! ## Walks from an `Apart` kernel -/

/-- The selected task is not PID 1. -/
theorem From.current {origin : KernelData} (ap : Apart T G origin) {α : Type} (f : Tid → SysM α)
    (h : ∀ tid, tid ≠ pid1 → Walk.From (Kept T G) origin (f tid)) :
    Walk.From (Kept T G) origin (getCurrent >>= f) := by
  intro ctx last v prior ran
  obtain ⟨tid, mid, got, rest⟩ := Walk.run_bind_ok ran
  obtain ⟨rfl, cur⟩ := ProvableZdr.Gate.Proof.run_getCurrent got
  exact h tid (fun eq => (prior ap).apart.away (eq ▸ cur)) prior rest

/-- The selected task's row is outside `T` and `G`. -/
theorem From.task {origin : KernelData} (ap : Apart T G origin) {α : Type} (f : Task → SysM α)
    (h : ∀ t : Task, t.fileTable ≠ T → t.process ≠ G → Walk.From (Kept T G) origin (f t)) :
    Walk.From (Kept T G) origin (getCurrentTask >>= f) := by
  intro ctx last v prior ran
  obtain ⟨t, mid, got, rest⟩ := Walk.run_bind_ok ran
  obtain ⟨rfl, cur⟩ := ProvableZdr.Gate.Proof.run_getCurrentTask got
  simp only [KernelData.currentTask?, Option.bind_eq_some_iff] at cur
  obtain ⟨tid, sel, row⟩ := cur
  have ne : tid ≠ pid1 := fun eq => (prior ap).apart.away (eq ▸ sel)
  obtain ⟨a, b⟩ := (prior ap).apart.others tid t ne row
  exact h t a b prior rest

/-! ## The walker hook -/

/-- A leaf `Kept T G a u` where an equation `f m … = some/ok (… u …)` produced `u`. -/
macro "kept_eq" t:term : tactic =>
  `(tactic| with_reducible refine Kept.trans ?_ (Kept.of_same ($t (by with_reducible assumption))))

/-- Close a field equation `u.x = k.x` by unfolding `u`. -/
macro "same_eq" : tactic => `(tactic| repeat' ((try dsimp only) <;> first
  | with_reducible rfl
  | split
  | ctunfold_lhs))

/-- The closers for `Kept T G k u`. -/
macro "kept_base" : tactic => `(tactic| first
  | with_reducible exact Kept.refl _
  | kept_eq Same.copyToUser
  | kept_eq Same.releaseOpenFile
  | kept_eq Same.releaseOpenFileChecked
  | kept_eq Same.releaseOpenFilesChecked
  | with_reducible exact Kept.of_same (Same.copyFilePages _ _ _ _)
  | with_reducible exact Kept.of_same (Same.failedStore _ _ _)
  | with_reducible exact Kept.of_same (Same.grow _ _ _ _ _ _)
  | with_reducible exact Kept.uncurrent _
  | with_reducible exact Kept.setTask_other (by assumption) _ (by assumption) (by assumption)
  | with_reducible exact Kept.table_other (by assumption) _
  | with_reducible exact Kept.install_other (by assumption) _ _ _
  | with_reducible exact Kept.select _ (by assumption)
  | (refine Kept.of_same (Same.of_fields ?_ ?_ ?_) <;> (same_eq; done)))

/-- Close `Kept T G k u` by unfolding the update. -/
macro "kept_leaf" : tactic => `(tactic| repeat' ((try dsimp only) <;> first
  | kept_base
  | (intros; injections; subst_vars; done)
  | (intros; injections; subst_vars; kept_base)
  | ((with_reducible show Walk.ExP _ _); intro _ _; (try dsimp only); kept_base)
  | ((with_reducible show Walk.ExP _ _); rintro ⟨_, _⟩ _; (try dsimp only); kept_base)
  | ((with_reducible show Walk.OptP _ _); rintro ⟨_, _⟩ _; (try dsimp only); kept_base)
  | ctowalk
  | split
  | ctunfold
  | ctktrans
  | cteq_route))

macro_rules | `(tactic| ctwalk_leaf) => `(tactic| ((with_reducible show Kept _ _ _ _); kept_leaf; done))

macro_rules
  | `(tactic| ctwalk_lemma) =>
    `(tactic| with_reducible refine From.current (by assumption) _ (fun _ _ => ?_))
macro_rules
  | `(tactic| ctwalk_lemma) =>
    `(tactic| with_reducible refine From.task (by assumption) _ (fun _ _ _ => ?_))

end ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable
