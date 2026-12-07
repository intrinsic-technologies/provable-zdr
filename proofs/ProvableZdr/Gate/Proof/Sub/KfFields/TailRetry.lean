import ProvableZdr.Gate.Proof.Sub.KfFields.TailGrowth
import ProvableZdr.Gate.Proof.Sub.KfFields.TailAliases
import ProvableZdr.Gate.Proof.Sub.KfFields.RetryWalk

namespace ProvableZdr.Gate.Proof.Sub.KfFields
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

namespace TailAliases

/-- Fixed physical inode pages below the allocation cursor carry their
permissions and private-file identity through every retry stack expansion. -/
theorem grow_at_tail {pred} {k : KernelData} {id start n stack}
    (upper : k.mappingAt? id ((start+n)*BackingStore.pageSize) = some stack)
    (alloc : PageAlloc k) (old : AtTail pred k)
    (carry : ∀ tid (a b : AddressSpace.Mapping), a.backing = b.backing → a.fileState = b.fileState →
      a.permissions = b.permissions → TailGrowth.privateFile a.kind = TailGrowth.privateFile b.kind →
      pred tid a → pred tid b) : AtTail pred (StackGrowth.grow k id start n stack.permissions stack.kind) := by
  let u := StackGrowth.grow k id start n stack.permissions stack.kind
  have fs : u.fileSystem = k.fileSystem := by unfold u StackGrowth.grow; split <;> rfl
  have tasks : u.tasks = k.tasks := by unfold u StackGrowth.grow; split <;> rfl
  intro size pages file q pb ge row tid t sp found space a m atByte offset backed
  have file' : k.fileSystem.contents.get? 7 = some (.known size pages) := fs ▸ file
  have present : k.task? tid = some t := by simpa only [KernelData.task?,←tasks] using found
  by_cases changed : id = t.space
  · subst id
    obtain ⟨beforeSpace,vm,_⟩ := Option.bind_eq_some_iff.mp upper
    have low := (privconst% ProvableZdr.Gate.Proof.Sub.KfFields.TailAliases
      ProvableZdr.Gate.Proof.Sub.KfFields.TailAliases.page_below) alloc file' row
    obtain ⟨prior,atOld,back,state,permissions,kind⟩ := TailGrowth.old_mapping upper vm space atByte backed low
    exact carry tid prior m (back.trans backed.symm) state permissions kind
      (old size pages file' ge row present vm atOld offset back)
  · have kept := TailGrowth.peer_space k changed start n stack.permissions stack.kind
    exact old size pages file' ge row present (kept ▸ space) atByte offset backed

class Compatible (pred : Tid → AddressSpace.Mapping → Prop) : Prop where
  transport : ∀ tid (a b : AddressSpace.Mapping), a.backing = b.backing → a.fileState = b.fileState →
    a.permissions = b.permissions → TailGrowth.privateFile a.kind = TailGrowth.privateFile b.kind →
    pred tid a → pred tid b

private instance : Compatible (fun _ _ => True) := ⟨fun _ _ _ _ _ _ _ h => h⟩

def privateModel (_ : Tid) (m : AddressSpace.Mapping) : Prop :=
  TailGrowth.privateFile m.kind = some 7 ∧ m.fileState = .file

instance : Compatible privateModel :=
  ⟨fun _ _ _ _ state _ kind h => ⟨kind ▸ h.1,state ▸ h.2⟩⟩

private def TailRead (base k : KernelData) : Prop :=
  ∀ size pages, base.fileSystem.contents.get? 7 = some (.known size pages) →
    ∀ {q pb}, size ≤ q → pages[q / BackingStore.pageSize]? = some pb →
      k.backing.read pb (q % BackingStore.pageSize) = base.backing.read pb (q % BackingStore.pageSize)

private structure RetryState (pred : Tid → AddressSpace.Mapping → Prop) (base k : KernelData) : Prop where
  files : k.fileSystem = base.fileSystem
  bounds : PageAlloc k
  avoid : Excluded k
  observed : AtTail pred k
  bytes : TailRead base k

private theorem rows {pred base k u} (h : RetryState pred base k) (origin : TaskSpaceOrigins k u)
    (spaces : u.spaces = k.spaces := by rfl) (fs : u.fileSystem = k.fileSystem := by rfl)
    (store : u.backing = k.backing := by rfl) : RetryState pred base u :=
  ⟨fs.trans h.files,h.bounds.step (.of_tables spaces fs origin (Nat.le_of_eq (congrArg BackingStore.nextPage store).symm)),
    of_rows h.avoid fs spaces origin,of_rows h.observed fs spaces origin,fun size pages file {_ _} tail row => by rw [store]; exact h.bytes size pages file tail row⟩

private instance (pred) [perm : Compatible pred] (base : KernelData) : RetryWalk.Property (RetryState pred base) where
  tables h tasks sp fs store _ _ := rows h (fun _ t hit => ⟨t,by simpa only [KernelData.task?,tasks] using hit,rfl⟩) sp fs store
  task {k i t a} h hit _ same _ := rows h ((privconst% ProvableZdr.Gate.Proof.CrossTask
    ProvableZdr.Gate.Proof.replaceOrigin) (fun _ t row => ⟨t,row,rfl⟩) hit same.symm)
  stores {k u} h edits := by
    obtain ⟨bound,kept⟩ := stores_origin edits h.avoid h.bounds
    have fs : u.fileSystem = k.fileSystem := by cases Procs.MemoryFrame.of_stores edits; rfl
    refine ⟨fs.trans h.files,bound,kept,(stores_origin edits h.observed h.bounds).2,?_⟩
    intro size pages file q pb tail row
    exact (stores_bytes edits h.avoid h.bounds (h.files ▸ file) tail row).trans (h.bytes size pages file tail row)
  queue {k} id info h := rows h ((privconst% ProvableZdr.Gate.Proof.CrossTask
    ProvableZdr.Gate.Proof.origins_modify) (fun _ t row => ⟨t,row,rfl⟩) id _ (fun _ => rfl))
  fatal {k} pid proc status members h := by
    have orig := (privconst% ProvableZdr.Gate.Proof.CrossTask ProvableZdr.Gate.Proof.startExitOrigin)
      (k := k) (base := k) (fun _ t row => ⟨t,row,rfl⟩) pid proc status members
    have fixed := Stored.groupExit k pid proc status members
    have fs := congrArg KernelData.fileSystem fixed.fields
    exact rows h orig fixed.spaces fs fixed.backing
  reap {k} pid parent total h := by
    apply rows h
    intro i t row
    change (k.reapProcess pid).task? i = some t at row
    simp only [KernelData.reapProcess,KernelData.task?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map] at row
    obtain ⟨b,hit,rfl⟩ := Option.map_eq_some_iff.mp row
    refine ⟨b,hit,?_⟩
    repeat' first | rfl | split
  grow {k id start n stack} upper h := by
    have fs : (StackGrowth.grow k id start n stack.permissions stack.kind).fileSystem = k.fileSystem := by
      unfold StackGrowth.grow; split <;> rfl
    refine ⟨fs.trans h.files,h.bounds.step (PageStep.retryGrowth upper h.bounds),
      grow_at_tail upper h.bounds h.avoid (fun _ a b back state perm kind old =>
        (TailGrowth.page_write_eq back state perm kind) ▸ old),grow_at_tail upper h.bounds h.observed perm.transport,?_⟩
    intro size pages file q pb ge row
    have low := (privconst% ProvableZdr.Gate.Proof.Sub.KfFields.TailAliases
      ProvableZdr.Gate.Proof.Sub.KfFields.TailAliases.page_below) h.bounds (h.files ▸ file) row
    exact (VM.stackGrowth_read_below _ _ _ _ _ _ _ _ low (Nat.mod_lt _ (by decide))).trans (h.bytes size pages file ge row)

end TailAliases
open TailAliases

/-- Excluding writable aliases for all allocated inode-7 tail bytes in the
source preserves each of those bytes across retry, including stack expansion,
CoW prefixes on faults and the post-retry driver sweep. -/
theorem file7_retry_tail_of_excluded {s u tid answers es} (mi : MachineInv s) (old : Excluded s.external)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    ∀ {size pages}, s.external.fileSystem.contents.get? 7 = some (.known size pages) →
      ∀ {q pb}, size ≤ q → pages[q / BackingStore.pageSize]? = some pb →
        u.external.backing.read pb (q % BackingStore.pageSize) =
          s.external.backing.read pb (q % BackingStore.pageSize) := by
  have next := RetryWalk.preserve (F := TailAliases.RetryState (fun _ _ => True) s.external) mi
    ⟨rfl,mi.peerPages.2,old,by unfold AtTail; intros; trivial,by unfold TailAliases.TailRead; intros; rfl⟩ step
  intro size pages file q pb tail row
  exact next.bytes size pages file tail row

end ProvableZdr.Gate.Proof.Sub.KfFields
