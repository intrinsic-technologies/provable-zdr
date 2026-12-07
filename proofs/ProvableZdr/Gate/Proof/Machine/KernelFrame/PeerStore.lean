import ProvableZdr.Gate.Proof.Machine.ParentBss
import ProvableZdr.Gate.Proof.Machine.ProcessMemory

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A peer operation keeps each isolated non-file PID-1 mapping, its physical isolation and
all its readable bytes. The allocation component composes through intermediate kernel states. -/
structure ParentReads (k u : KernelData) : Prop where
  alloc : PageAlloc k → PageAlloc u
  page : PageAlloc k → ∀ a m pb, (k.space? ⟨0⟩).bind (·.mappingAt? a) = some m →
    m.kind.filePage? = none → m.backing = some pb → IsolatedPage k pb →
    (u.space? ⟨0⟩).bind (·.mappingAt? a) = some m ∧ IsolatedPage u pb ∧
      ∀ off < BackingStore.pageSize, u.backing.read pb off = k.backing.read pb off

namespace ParentReads

theorem refl (k : KernelData) : ParentReads k k :=
  ⟨id, fun _ _ _ _ mapped _ _ safe => ⟨mapped, safe, fun _ _ => rfl⟩⟩

theorem trans {k v u : KernelData} (first : ParentReads k v) (last : ParentReads v u) : ParentReads k u := by
  refine ⟨last.alloc ∘ first.alloc, ?_⟩
  intro alloc a m pb mapped kind back safe
  obtain ⟨mid, apart, bytes⟩ := first.page alloc a m pb mapped kind back safe
  obtain ⟨now, kept, after⟩ := last.page (first.alloc alloc) a m pb mid kind back apart
  exact ⟨now, kept, fun off bound => (after off bound).trans (bytes off bound)⟩

theorem of_pageStep {k u} (step : PageStep k u)
    (mapping : ∀ a m, (k.space? ⟨0⟩).bind (·.mappingAt? a) = some m → m.kind.filePage? = none →
      (u.space? ⟨0⟩).bind (·.mappingAt? a) = some m)
    (bytes : ∀ pb, IsolatedPage k pb → ∀ off < BackingStore.pageSize,
      u.backing.read pb off = k.backing.read pb off) : ParentReads k u :=
  ⟨fun alloc => alloc.step (step alloc), fun alloc a m pb hit kind _ safe =>
    ⟨mapping a m hit kind, safe.of_pageFrame (step alloc), bytes pb safe⟩⟩

theorem of_same {k u : KernelData} (step : PageStep k u)
    (vm : u.space? ⟨0⟩ = k.space? ⟨0⟩ := by rfl) (store : u.backing = k.backing := by rfl) : ParentReads k u :=
  of_pageStep step (fun _ _ hit _ => vm ▸ hit) (fun _ _ _ _ => by rw [store])

theorem of_tables {k u : KernelData} (tasks : u.tasks = k.tasks := by rfl)
    (spaces : u.spaces = k.spaces := by rfl) (files : u.fileSystem = k.fileSystem := by rfl)
    (store : u.backing = k.backing := by rfl) : ParentReads k u :=
  of_same (.of_frame (.of_tables spaces files (fun _ t row =>
    ⟨t, by simpa only [KernelData.task?, tasks] using row, rfl⟩)
    (Nat.le_of_eq (congrArg BackingStore.nextPage store).symm)))
    (by simp only [KernelData.space?, spaces]) store

/-- lean-x86's `LinuxUserProofs.Execution.modifySpace_self`; the library no longer
imports `ExampleProofs`. -/
private theorem space?_modifySpace_self (s : KernelData) (id : AddressSpaceId)
    (f : AddressSpace → AddressSpace) : (s.modifySpace id f).space? id = (s.space? id).map f := by
  simp [KernelData.modifySpace, KernelData.space?]

private theorem copyFilePage {k u : KernelData} {id page} (copied : k.copyFilePage id page = some u) :
    ParentReads k u := by
  refine of_pageStep (PageStep.copyFilePage copied) ?_ (fun _ safe _ bound =>
    BssStep.copyFilePage_read_below copied safe.2.1 bound)
  intro a m source kind
  unfold KernelData.copyFilePage at copied
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copied
  obtain ⟨sp, vm, ⟨replacement, store⟩, fixed, rfl⟩ := copied
  by_cases parent : id = ⟨0⟩
  · subst id
    rw [vm, Option.bind_some] at source
    rw [space?_modifySpace_self]
    change ((k.space? ⟨0⟩).map _).bind _ = _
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

/-- The physical stores made by a peer, including every successful CoW repair preceding a
failed user copy, preserve all isolated parent mappings that do not name a file page. -/
theorem of_stores {k u actor} (trace : StoreEdits k u) (peer : actor ≠ pid1)
    (current : ∀ i, k.current = some i → i = actor) : ParentReads k u := by
  induction trace with
  | refl => exact .refl _
  | page copied => exact copyFilePage copied
  | @backing k store sp address bytes chosen written =>
    apply of_pageStep (k := k) (u := {k with backing := store}) (.of_frame (.of_tables rfl rfl (fun _ t f => ⟨t,f,rfl⟩)
      (Nat.le_of_eq (VM.writeBytes_nextPage written).symm))) (fun _ _ hit _ => hit)
    intro pb safe off bound
    unfold KernelData.currentSpace? KernelData.currentTask? at chosen
    obtain ⟨task, found, space⟩ := Option.bind_eq_some_iff.mp chosen
    obtain ⟨tid, selected, row⟩ := Option.bind_eq_some_iff.mp found
    have excludes := (safe.1.peer tid task (current tid selected ▸ peer) row).2 sp space
    exact BssStep.writeBytes_read_omit_page excludes bound written
  | @trans k v u first _ ih last =>
    have same : v.current = k.current := by cases Procs.MemoryFrame.of_stores first; rfl
    exact (ih current).trans (last (fun i selected => current i (same ▸ selected)))

end ParentReads
end ProvableZdr.Gate.Proof.KernelFrame
