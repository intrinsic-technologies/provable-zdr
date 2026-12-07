import ProvableZdr.Gate.Proof.MachineProcsNotifications

namespace ProvableZdr.Gate.Proof.Procs
open LinuxUser

private theorem spaceId_compare (a b : AddressSpaceId) :
    compare a b = compare a.val b.val := by
  cases a; cases b
  simp [compare, instOrdAddressSpaceId.ord]

local instance : Std.TransCmp (compare : AddressSpaceId → AddressSpaceId → Ordering) where
  eq_swap {a b} := by
    rw [spaceId_compare, spaceId_compare]
    exact Std.OrientedCmp.eq_swap
  isLE_trans {a b c} := by
    rw [spaceId_compare, spaceId_compare, spaceId_compare]
    exact Std.TransCmp.isLE_trans

private theorem modify_space {k : KernelData} {child} (old : Facts k child)
    (id : AddressSpaceId) (edit : AddressSpace → AddressSpace) : Facts (k.modifySpace id edit) child := by
  refine ⟨old.domain.of_domains (u := k.modifySpace id edit) (fun _ m => m) (fun _ m => m),
    ?_,old.groups,old.fork.of_tables rfl rfl rfl,old.parents.of_processes rfl,old.leaders.of_tables rfl,
    old.noNotification,old.initParent.of_processes rfl, old.waits.of_tasks rfl⟩
  have tasks := old.tasks
  unfold KernelData.tasksValid at tasks ⊢
  have keys : (k.modifySpace id edit).spaces.contains = k.spaces.contains :=
    funext fun _ => Std.TreeMap.contains_modify
  rw [keys]
  exact tasks

/-- Retrying a copy after growing its stack can allocate and zero pages and
extend the VMA. No process-table resource check depends on the contents of
an existing address space. -/
theorem Facts.grow {k : KernelData} {child} (old : Facts k child) (id start count perm kind) :
    Facts (StackGrowth.grow k id start count perm kind) child := by
  unfold StackGrowth.grow
  split
  · exact old
  · apply modify_space
    unfold KernelData.mapFreshPages
    apply modify_space
    exact old.backing (back := (k.allocateZeroed count).2.backing) rfl

private theorem copy_page {k : KernelData} {child} (old : ReachedFacts k child) (id page) :
    ReachedFacts ((k.copyFilePage id page).getD k) child := by
  cases eq : k.copyFilePage id page with
  | none => exact old
  | some u =>
    unfold KernelData.copyFilePage at eq
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at eq
    obtain ⟨_,_,⟨_,back⟩,_,rfl⟩ := eq
    exact ⟨modify_space (old.toFacts.backing (back := back) rfl) _ _,old.noNotification⟩

/-- One copy-on-write page repair: new backing and the mapping of an existing space. -/
theorem Facts.copyFilePage {k u : KernelData} {child id page} (old : Facts k child)
    (eq : k.copyFilePage id page = some u) : Facts u child := by
  unfold KernelData.copyFilePage at eq
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at eq
  obtain ⟨_,_,⟨_,back⟩,_,rfl⟩ := eq
  exact modify_space (old.backing (back := back) rfl) _ _

/-- Copy-on-write repairs before a kernel store preserve the process field
even when the eventual byte store fails. -/
theorem ReachedFacts.copy_pages {k : KernelData} {child} (old : ReachedFacts k child) (id address count) :
    ReachedFacts (k.copyFilePages id address count) child := by
  have go (k : KernelData) (page n : Nat) (atPage : ReachedFacts k child) :
      ReachedFacts (KernelData.copyFilePages.go id k page n) child := by
    induction n generalizing k page with
    | zero => exact atPage
    | succ n ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | exact atPage | exact ih _ _ (copy_page atPage id page) | split
  unfold KernelData.copyFilePages
  split <;> first | exact old | exact go _ _ _ old

/-- A successful wait-status or rseq copyout only changes backing and
existing address spaces. -/
theorem ReachedFacts.copy_to_user {k u : KernelData} {child addr bytes} (old : ReachedFacts k child)
    (copy : k.copyToUser addr bytes = some u) : ReachedFacts u child := by
  unfold KernelData.copyToUser at copy
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
  obtain ⟨task,_,_,_,back,_,rfl⟩ := copy
  exact (old.copy_pages task.space addr bytes.length).backing (back := back) rfl

end ProvableZdr.Gate.Proof.Procs
