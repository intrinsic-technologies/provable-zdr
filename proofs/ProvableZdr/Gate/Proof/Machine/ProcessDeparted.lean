import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReleaseWalk
import ProvableZdr.Gate.Proof.Machine.ProcessReleaseFile
import ProvableZdr.Gate.Proof.Machine.ProcessResourceTables

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs Released

namespace Departed

private structure State (base : KernelData) (child : Option Tid) (k : KernelData) : Prop where
  handler : HandlerState child k
  sockets : OnlyVsockSockets k
  tasks : k.tasks = base.tasks
  groups : k.processes = base.processes

private theorem State.modifyTable {base child k} (h : State base child k) (id f) : State base child (k.modifyFileTable id f) :=
  ⟨h.handler.modifyFileTable id f, h.sockets, h.tasks, h.groups⟩

private theorem State.timeBacking {base child k} (h : State base child k) (time := k.time) (backing := k.backing) :
    State base child {k with time, backing} := ⟨h.handler.withIO (time := time) (backing := backing), h.sockets, h.tasks, h.groups⟩

private theorem State.unshared {base child k} (h : State base child k) {α : Type} [BEq α] [LawfulBEq α]
    (field : Task → α) {id : α} (free : ((live base).any (fun p => field p.2 == id)) = false)
    {tid t} (found : k.task? tid = some t) (held : t.holdsResources = true) : id ≠ field t := by
  have source : base.task? tid = some t := by simpa only [KernelData.task?, h.tasks] using found
  have member : (tid, t) ∈ live base := List.mem_filter.mpr ⟨Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr source, held⟩
  have off := List.any_eq_false.mp free (tid, t) member
  rintro rfl
  simp at off

private theorem spaceCmp (a b : AddressSpaceId) : compare a b = compare a.val b.val := by
  cases a; cases b; simp [compare, instOrdAddressSpaceId.ord]

private theorem fsCmp (a b : FsContextId) : compare a b = compare a.val b.val := by
  cases a; cases b; simp [compare, instOrdFsContextId.ord]

local instance : Std.TransCmp (compare : AddressSpaceId → AddressSpaceId → Ordering) where
  eq_swap := by intros; simp only [spaceCmp]; exact Std.OrientedCmp.eq_swap
  isLE_trans := by intros; simp only [spaceCmp] at *; exact Std.TransCmp.isLE_trans (by assumption) (by assumption)

local instance : Std.TransCmp (compare : FsContextId → FsContextId → Ordering) where
  eq_swap := by intros; simp only [fsCmp]; exact Std.OrientedCmp.eq_swap
  isLE_trans := by intros; simp only [fsCmp] at *; exact Std.TransCmp.isLE_trans (by assumption) (by assumption)

open scoped LinuxUserProofs.VM.FileTableOrder in
private theorem eraseTable {base child k} (h : State base child k) (id)
    (free : ((live base).any (fun p => p.2.fileTable == id)) = false) :
    State base child {k with fileTables := k.fileTables.erase id} := by
  refine ⟨h.handler.resourceTables _ _ _ ?_, h.sockets, h.tasks, h.groups⟩
  intro tid t found held before
  have ne := h.unshared Task.fileTable free found held
  have cmp : compare id t.fileTable ≠ .eq := fun eq => ne (Std.LawfulEqCmp.eq_of_compare eq)
  simpa only [Std.TreeMap.contains_erase, bne_iff_ne.mpr cmp, Bool.true_and] using before

private theorem eraseSpace {base child k} (h : State base child k) (id)
    (free : ((live base).any (fun p => p.2.space == id)) = false) :
    State base child {k with spaces := k.spaces.erase id} := by
  refine ⟨h.handler.resourceTables _ _ _ ?_, h.sockets, h.tasks, h.groups⟩
  intro tid t found held before
  have ne := h.unshared Task.space free found held
  have cmp : compare id t.space ≠ .eq := by
    rw [spaceCmp]
    intro eq
    have vals := Std.LawfulEqCmp.eq_of_compare (cmp := compare) eq
    exact ne (congrArg AddressSpaceId.mk vals)
  simpa only [Std.TreeMap.contains_erase, bne_iff_ne.mpr cmp, Bool.true_and] using before

private theorem eraseContext {base child k} (h : State base child k) (id)
    (free : ((live base).any (fun p => p.2.fsContext == id)) = false) :
    State base child {k with fsContexts := k.fsContexts.erase id} := by
  refine ⟨h.handler.resourceTables _ _ _ ?_, h.sockets, h.tasks, h.groups⟩
  intro tid t found held before
  have ne := h.unshared Task.fsContext free found held
  have cmp : compare id t.fsContext ≠ .eq := by
    rw [fsCmp]
    intro eq
    have vals := Std.LawfulEqCmp.eq_of_compare (cmp := compare) eq
    exact ne (congrArg FsContextId.mk vals)
  simpa only [Std.TreeMap.contains_erase, bne_iff_ne.mpr cmp, Bool.true_and] using before

private theorem eraseUnused {base child k} (h : State base child k) (t : Task) (sp ft fs)
    (spaces : sp = k.spaces ∨ (sp = k.spaces.erase t.space ∧
      ((live base).any (fun p => p.2.space == t.space)) = false))
    (tables : ft = k.fileTables ∨ (ft = k.fileTables.erase t.fileTable ∧
      ((live base).any (fun p => p.2.fileTable == t.fileTable)) = false))
    (contexts : fs = k.fsContexts ∨ (fs = k.fsContexts.erase t.fsContext ∧
      ((live base).any (fun p => p.2.fsContext == t.fsContext)) = false)) :
    State base child {k with spaces := sp, fileTables := ft, fsContexts := fs} := by
  rcases spaces with rfl | ⟨rfl, space⟩ <;> rcases tables with rfl | ⟨rfl, tab⟩ <;>
    rcases contexts with rfl | ⟨rfl, fs⟩
  all_goals first
    | exact h
    | exact eraseContext h _ fs
    | exact eraseTable h _ tab
    | exact eraseSpace h _ space
    | exact eraseContext (eraseTable h _ tab) _ fs
    | exact eraseContext (eraseSpace h _ space) _ fs
    | exact eraseTable (eraseSpace h _ space) _ tab
    | exact eraseContext (eraseTable (eraseSpace h _ space) _ tab) _ fs

private theorem checked {base child k} (fd) (h : State base child k) : Holds (State base child) (k.releaseOpenFileCheckedE fd) := by
  rintro ⟨u, es⟩ ran
  exact ⟨h.handler.releaseChecked h.sockets ran, (Files.release_open_survivors h.sockets ran).protocols h.sockets,
    (Quiet.releaseChecked h.sockets ran).tasks.trans h.tasks, (Quiet.releaseChecked h.sockets ran).processes.trans h.groups⟩

private theorem unchecked {base child k} (fd) (h : State base child k) : Holds (State base child) (k.releaseOpenFileE fd) := by
  rintro ⟨u, es⟩ ran
  exact ⟨h.handler.releaseFile h.sockets ran, (Files.release_one_survivors h.sockets ran).protocols h.sockets,
    (Quiet.releaseOpenFile h.sockets ran).tasks.trans h.tasks, (Quiet.releaseOpenFile h.sockets ran).processes.trans h.groups⟩

/-- All descriptor releases and resource-table removals during a single task's departure
preserve the tables needed by the live tasks. -/
theorem release_frame {k u : KernelData} {child task es} (h : HandlerState child k) (sockets : OnlyVsockSockets k)
    (ran : k.releaseDepartedE [task] = .ok (u, es)) :
    HandlerState child u ∧ OnlyVsockSockets u ∧ u.tasks = k.tasks ∧ u.processes = k.processes := by
  have rules : KernelFrame.ReleaseRules k (State k child) :=
    ⟨State.modifyTable, fun old time last eq => by
      rcases eq with rfl | rfl <;> exact old.timeBacking (time := time) (backing := _),
      checked, unchecked, eraseUnused⟩
  have after := KernelFrame.release_fold rules ⟨h, sockets, rfl, rfl⟩ ran
  exact ⟨after.handler, after.sockets, after.tasks, after.groups⟩

theorem release {k u : KernelData} {child task es} (h : HandlerState child k) (sockets : OnlyVsockSockets k)
    (ran : k.releaseDepartedE [task] = .ok (u, es)) : HandlerState child u :=
  (release_frame h sockets ran).1

end Departed
end ProvableZdr.Gate.Proof.Procs
