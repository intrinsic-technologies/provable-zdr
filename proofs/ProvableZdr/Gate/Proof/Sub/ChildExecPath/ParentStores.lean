import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Isolation
import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerStore

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

/-- The common frame for copies to PID 1. It protects both the child's
non-file mappings and the old physical bytes in the child's private pages. -/
structure ParentStores (k u : KernelData) : Prop where
  pages : PageStep k u
  mapping : ∀ spaceId a m, k.mappingAt? spaceId a = some m → m.kind.filePage? = none →
    u.mappingAt? spaceId a = some m
  read : ∀ pb, ChildPage k pb → ∀ off < BackingStore.pageSize, u.backing.read pb off = k.backing.read pb off

theorem ParentStores.refl (k) : ParentStores k k := ⟨.refl _,fun _ _ _ h _ => h,fun _ _ _ _ => rfl⟩

theorem ParentStores.trans {k m u} (first : ParentStores k m) (last : ParentStores m u)
    (alloc : PageAlloc k) : ParentStores k u :=
  ⟨first.pages.trans last.pages, fun sid a m found kind => last.mapping sid a m (first.mapping sid a m found kind) kind,
    fun pb page off bound => (last.read pb (page.of_frame (first.pages alloc)) off bound).trans (first.read pb page off bound)⟩

private theorem copy_mapping {k u : KernelData} {id page spaceId a m} (copied : k.copyFilePage id page = some u)
    (source : k.mappingAt? spaceId a = some m) (kind : m.kind.filePage? = none) : u.mappingAt? spaceId a = some m := by
  unfold KernelData.mappingAt? at source ⊢
  unfold KernelData.copyFilePage at copied
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copied
  obtain ⟨sp, vm, ⟨replacement, store⟩, fixed, rfl⟩ := copied
  by_cases parent : id = spaceId
  · subst id
    rw [vm, Option.bind_some] at source
    rw [LinuxUserProofs.Execution.modifySpace_self]
    change ((k.space? spaceId).map _).bind _ = _
    rw [vm, Option.map_some, Option.bind_some]
    by_cases atPage : a / BackingStore.pageSize = page
    · unfold AddressSpace.copyFilePage at fixed
      change sp.mapping? (a / BackingStore.pageSize) = _ at source
      rw [atPage] at source
      rw [source] at fixed
      exfalso
      cases perm : m.kind <;> simp [perm, AddressSpace.BackingKind.filePage?] at kind fixed <;> cases b : m.backing <;> simp_all
    · simp only [AddressSpace.mappingAt?, AddressSpace.mapping?, AddressSpace.setPage,
        AddressSpace.region?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify] at source ⊢
      rw [ite_eq_right (by simpa using Ne.symm atPage)]
      exact source
  · rw [TwoProcessFrame.modifySpace_peer _ parent _]
    exact source

/-- Includes partial copy-on-write before a failed user copy or scalar store. -/
theorem ParentStores.of_edits {k u} (trace : StoreEdits k u) (alloc : PageAlloc k)
    (parent : ∀ t, k.currentTask? = some t → t.space = ⟨0⟩) : ParentStores k u := by
  induction trace with
  | refl => exact .refl _
  | page copied =>
    exact ⟨PageStep.copyFilePage copied,fun _ _ _ hit kind => copy_mapping copied hit kind,
      fun _ safe _ bound => BssStep.copyFilePage_read_below copied safe.allocated bound⟩
  | @backing k b sp a bytes chosen written =>
    refine ⟨.of_frame (.of_tables rfl rfl (fun _ t f => ⟨t,f,rfl⟩)
      (Nat.le_of_eq (VM.writeBytes_nextPage written).symm)),fun _ _ _ found _ => found,?_⟩
    intro pb safe off bound
    unfold KernelData.currentSpace? at chosen
    obtain ⟨t,found,space⟩ := Option.bind_eq_some_iff.mp chosen
    exact BssStep.writeBytes_read_omit_page (safe.parent sp (parent _ found ▸ space)) bound written
  | @trans k v u first last ih tail =>
    have firstFrame := ih alloc parent
    have cur : v.currentTask? = k.currentTask? := by cases Procs.MemoryFrame.of_stores first; rfl
    exact firstFrame.trans (tail (alloc.step (firstFrame.pages alloc)) (fun t found => parent t (cur ▸ found))) alloc

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
