import ProvableZdr.Gate.Proof.Sub.ChildExecPath.HandlerStorage
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.PeerBytes

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

/-- A parent operation can update its own VM and private backing. Every other
address space keeps its original page tables and every private child page keeps its bytes. -/
structure ParentMemory (k u : KernelData) : Prop where
  pages : PageStep k u
  space : ∀ sid : AddressSpaceId, sid ≠ ⟨0⟩ → u.space? sid = k.space? sid
  read : ∀ pb, ChildPage k pb → ∀ off < BackingStore.pageSize, u.backing.read pb off = k.backing.read pb off

namespace ParentMemory

theorem refl (k) : ParentMemory k k := ⟨.refl _,fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem trans {k v u} (first : ParentMemory k v) (last : ParentMemory v u) (alloc : PageAlloc k) :
    ParentMemory k u :=
  ⟨first.pages.trans last.pages,fun sid off => (last.space sid off).trans (first.space sid off),
    fun pb page off bound => (last.read pb (page.of_frame (first.pages alloc)) off bound).trans
      (first.read pb page off bound)⟩

theorem of_same {k u : KernelData} (pages : PageStep k u) (mem : SameMemory k u) : ParentMemory k u :=
  ⟨pages,fun sid _ => by simp only [KernelData.space?,mem.spaces],fun _ _ _ _ => by rw [mem.backing]⟩

theorem of_tables {k u : KernelData} (tasks : TaskSpaceOrigins k u)
    (spaces : u.spaces = k.spaces := by rfl) (files : u.fileSystem = k.fileSystem := by rfl)
    (backing : u.backing = k.backing := by rfl) : ParentMemory k u :=
  of_same (.of_frame (.of_tables spaces files tasks (Nat.le_of_eq (congrArg BackingStore.nextPage backing).symm)))
    ⟨spaces,backing⟩

private theorem copy_file_space {k u : KernelData} {q} (copy : k.copyFilePage ⟨0⟩ q = some u)
    (id : AddressSpaceId) (off : id ≠ ⟨0⟩) : u.space? id = k.space? id := by
  unfold KernelData.copyFilePage at copy
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
  obtain ⟨sp,vm,⟨fixed,store⟩,updated,rfl⟩ := copy
  exact TwoProcessFrame.modifySpace_peer _ (Ne.symm off) _

private theorem copy_pages_space (k : KernelData) (addr n : Nat) (id : AddressSpaceId) (off : id ≠ ⟨0⟩) :
    (k.copyFilePages ⟨0⟩ addr n).space? id = k.space? id := by
  have loop (g : KernelData) (q count : Nat) : (KernelData.copyFilePages.go ⟨0⟩ g q count).space? id = g.space? id := by
    induction count generalizing g q with
    | zero => rfl
    | succ n ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | rfl | split
      rw [ih]
      cases copy : g.copyFilePage ⟨0⟩ q with
      | none => rfl
      | some v => exact copy_file_space copy id off
  unfold KernelData.copyFilePages
  split <;> first | rfl | apply loop

theorem copy {k u : KernelData} {addr bytes} (alloc : PageAlloc k)
    (parent : ∀ t, k.currentTask? = some t → t.space = ⟨0⟩)
    (copied : k.copyToUser addr bytes = some u) : ParentMemory k u := by
  have frame := ParentStores.of_edits (.copy copied) alloc parent
  refine ⟨frame.pages,?_,frame.read⟩
  unfold KernelData.copyToUser at copied
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copied
  obtain ⟨t,found,sp,vm,b,written,rfl⟩ := copied
  rw [parent _ found] at *
  exact copy_pages_space k addr bytes.length

theorem failed (k : KernelData) (addr n : Nat) (alloc : PageAlloc k)
    (parent : ∀ t, k.currentTask? = some t → t.space = ⟨0⟩) : ParentMemory k (k.failedStore addr n) := by
  have frame := ParentStores.of_edits (.failedStore k addr n) alloc parent
  refine ⟨frame.pages,?_,frame.read⟩
  intro id off
  unfold KernelData.failedStore
  cases found : k.currentTask? with
  | none => rfl
  | some t =>
    dsimp only
    rw [parent _ found]
    repeat' first | rfl | split
    apply List.foldlRecOn (motive := fun v : KernelData => v.space? id = k.space? id) _ _ rfl
    intro v prev q _
    cases copy : v.copyFilePage ⟨0⟩ q with
    | none => exact prev
    | some next => exact (copy_file_space copy id off).trans prev

theorem grow {k : KernelData} {start count : Nat} {stack : AddressSpace.Mapping}
    (upper : k.mappingAt? ⟨0⟩ ((start+count)*BackingStore.pageSize) = some stack) :
    ParentMemory k (StackGrowth.grow k ⟨0⟩ start count stack.permissions stack.kind) := by
  refine ⟨PageStep.retryGrowth upper,?_,fun pb page off bound =>
    VM.stackGrowth_read_below k ⟨0⟩ start count pb off _ _ page.allocated bound⟩
  intro sid off
  unfold StackGrowth.grow
  split
  · rfl
  · rw [TwoProcessFrame.modifySpace_peer _ (Ne.symm off) _]
    exact TwoProcessFrame.modifySpace_peer _ (Ne.symm off) _

end ParentMemory
end ProvableZdr.Gate.Proof.Sub.ChildExecPath
