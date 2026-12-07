import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseGroup
import ProvableZdr.Gate.Proof.Sub.KfFields.RetryWalk

namespace ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame Sub.ChildExecPath

/-- While the handler borrows the CPU, other tasks are bounded by the
original owner. A group exit is allowed to clear the temporary selection. -/
structure Body (id : Tid) (owner : Option Tid) (k : KernelData) : Prop where
  selected : ∀ q, k.current = some q → id = q
  others : ∀ q, q ≠ id → ∀ t, k.task? q = some t → Allowed owner q t.phase

theorem Body.tables {id owner k u} (old : Body id owner k) (tasks : u.tasks = k.tasks)
    (current : u.current = k.current) : Body id owner u := by
  refine ⟨fun q on => old.selected q (current.symm.trans on), ?_⟩
  exact fun q away t row => old.others q away t (by simpa only [KernelData.task?, tasks] using row)

theorem Body.frame {id owner k u} (old : Body id owner k) (rows : PhaseFrame k u)
    (current : ∀ q, u.current = some q → id = q) : Body id owner u := by
  refine ⟨current, ?_⟩
  intro q away t hit
  cases exit : t.exitWork with
  | some w => exact allowed_of_exit exit
  | none =>
    obtain ⟨a, row, same⟩ := rows q t hit exit
    exact same ▸ old.others q away a row

theorem Body.set {id owner k} (old : Body id owner k) (t : Task) : Body id owner (k.setTask id t) := by
  refine ⟨old.selected, fun who away v hit => old.others who away v ?_⟩
  rwa [task?_setTask, ite_eq_right (Ne.symm away)] at hit

instance bodyProperty {id owner} : RetryWalk.BodyProperty (Body id owner) where
  tables old tasks _ _ _ _ _ _ cur := old.tables tasks cur
  task old _ _ _ _ selected := (old.selected _ selected) ▸ old.set _
  stores old edits := by cases Procs.MemoryFrame.of_stores edits; exact old.tables rfl rfl
  queue tid info old := old.frame (.modify _ tid _ (fun _ _ => rfl)) old.selected
  fatal pid proc status members old :=
    old.frame (PhaseFrame.groupExit _ pid proc status members) (fun _ => nofun)
  reap {k} pid parent total old := by
    refine ⟨old.selected, ?_⟩
    intro q away t row
    change (k.reapProcess pid).tasks[q]? = some t at row
    simp only [KernelData.reapProcess, Std.TreeMap.getElem?_map] at row
    obtain ⟨b, hit, eq⟩ := Option.map_eq_some_iff.mp row
    have src := old.others q away b hit
    split at eq
    · split at eq
      · cases eq; trivial
      · cases eq; exact src
    · cases eq; exact src
  grow {k sp start n m} _ old := old.tables (Procs.grow_tables k sp start n m.permissions m.kind).1
    (Procs.grow_tables k sp start n m.permissions m.kind).2

theorem body_start {k : KernelData} {id t e} (old : Rows k.current k) (row : k.task? id = some t)
    (ready : Files.DeliveryReady k) (noKvm : VM.NoKvm k) (sockets : OnlyVsockSockets k) :
    RetryWalk.State (Body id k.current) (Resume.started k id t e) := by
  unfold Resume.started
  refine ⟨Body.set (k := {k with current := some id}) ⟨fun q => Option.some.inj,
    fun q _ u hit => old q u hit⟩ _, ⟨ready.root, ?_, ready.actions⟩,
    ⟨noKvm.files, noKvm.vms⟩, sockets⟩
  rw [task?_setTask]
  split
  · subst id; have same := ready.init; rw [row] at same; exact same
  · exact ready.init

end ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
