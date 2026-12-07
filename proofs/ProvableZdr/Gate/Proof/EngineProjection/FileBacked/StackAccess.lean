import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Growth
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentAction

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- User-copy retries identify the grows-down VMA at the top of the new interval. -/
def StackAt (k : KernelData) (id : AddressSpaceId) (page : Nat) : Prop :=
  ∃ sp key r, k.space? id = some sp ∧ sp.region? page = some (key,r) ∧ r.growsDown = true

private theorem StackAt.of_outcome {k id limits addr start count perm kind}
    (out : StackGrowth.outcome k id limits addr = .grows start count perm kind) : StackAt k id (start+count) := by
  unfold StackGrowth.outcome at out
  split at out <;> try contradiction
  rename_i sp row
  try dsimp only at out
  split at out <;> try contradiction
  split at out <;> try contradiction
  rename_i top m above
  try dsimp only at out
  cases down : m.growsDown with
  | false => simp [down] at out
  | true =>
    simp only [down,Bool.not_true,Bool.false_eq_true,ite_false] at out
    split at out <;> try contradiction
    cases out
    obtain ⟨lookup,gt,_⟩ := (VM.entryGT_iff _ _ _ _).mp above
    rw [LinuxUserProofs.Memory.getElem?_mappings] at lookup
    unfold AddressSpace.mapping? at lookup
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at lookup
    obtain ⟨_,_,⟨key,r⟩,found,rfl⟩ := lookup
    rw [show addr / BackingStore.pageSize + (top - addr / BackingStore.pageSize) = top by omega]
    exact ⟨sp,key,r,row,found,down⟩

theorem StackAt.access {k id limits a addr len start count perm kind}
    (out : StackGrowth.accessOutcome k id limits a addr len = .grows start count perm kind) :
    StackAt k id (start+count) := by
  unfold StackGrowth.accessOutcome at out
  split at out <;> try contradiction
  dsimp only at out
  split at out <;> first | contradiction | exact StackAt.of_outcome out

theorem StackAt.anon {k id page m} (stack : StackAt k id page) (h : KernelLayout k)
    (atTop : k.mappingAt? id (page * BackingStore.pageSize) = some m) : m.kind.filePage? = none := by
  obtain ⟨sp,key,r,row,found,down⟩ := stack
  simp only [KernelData.mappingAt?,row,Option.bind_some,AddressSpace.mappingAt?,
    Nat.mul_div_cancel _ (by decide : 0 < BackingStore.pageSize)] at atTop
  apply (h.2 _ _ row).bounds.down atTop
  unfold AddressSpace.mapping? at atTop
  simp only [found,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at atTop
  obtain ⟨_,_,_,rfl,rfl⟩ := atTop
  exact down

/-- Between two buffer checks, page copying can change physical page numbers.
The region identified by a subsequent growth error still exists in the original kernel. -/
structure CopyStep (k u : KernelData) : Prop where
  layout : KernelLayout k → KernelLayout u
  stack : ∀ {id page}, StackAt u id page → StackAt k id page

theorem CopyStep.tables {k u : KernelData} (eq : memoryTables u = memoryTables k) : CopyStep k u :=
  ⟨fun h => h.of_spaces eq,by
    rintro id page ⟨sp,key,r,found,region,down⟩
    exact ⟨sp,key,r,by simpa only [KernelData.space?, show u.spaces = k.spaces from congrArg Prod.fst eq] using found,region,down⟩⟩

theorem CopyStep.trans {k v u} (a : CopyStep k v) (b : CopyStep v u) : CopyStep k u :=
  ⟨b.layout ∘ a.layout, fun stack => a.stack (b.stack stack)⟩

theorem CopyStep.copyPage {k u : KernelData} {id page} (copy : k.copyFilePage id page = some u) : CopyStep k u := by
  refine ⟨fun h => h.copyPage copy,?_⟩
  unfold KernelData.copyFilePage at copy
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
  obtain ⟨sp,hit,⟨m,b⟩,made,rfl⟩ := copy
  rintro slot atPage ⟨a,key,r,row,region,down⟩
  rw [Sub.KfFields.SpaceValid.SpacesValid.space?_modifySpace] at row
  split at row
  · obtain ⟨old,found,rfl⟩ := Option.map_eq_some_iff.mp row
    exact ⟨old,key,r,found,region,down⟩
  · exact ⟨a,key,r,row,region,down⟩

theorem CopyStep.store {k u} (edits : KernelFrame.StoreEdits k u) : CopyStep k u := by
  induction edits with
  | refl | backing => exact .tables rfl
  | page copy => exact .copyPage copy
  | trans _ _ a b => exact a.trans b

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
