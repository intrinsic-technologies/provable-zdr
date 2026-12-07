import ProvableZdr.Gate.Proof.Files.WeightsStorage
import ProvableZdr.Gate.Proof.Files.Dispatch

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

/-- Lift equality of the file tree and backing, including driver-release
sweeps that remove KVM objects and adjust another address space. -/
theorem weights_storage_of_same {first : Nat} {k u : KernelData} (old : WeightsStorage first k)
    (tree : u.fileSystem = k.fileSystem) (back : u.backing = k.backing) :
    WeightsStorage first u ∧ WeightsFileFrame first k u := by
  refine ⟨⟨(by rw [back]; exact old.cursor),fun size ps got => old.contents size ps (tree ▸ got)⟩,?_⟩
  exact ⟨congrArg FileSystem.directories tree,congrArg FileSystem.nextFile tree,
    fun i => congrArg (fun fs : FileSystem => fs.metadata.get? i) tree,
    fun i _ => congrArg (fun fs : FileSystem => fs.contents.get? i) tree,fun p _ off _ => congrArg
      (fun b : BackingStore => b.read p off) back⟩

theorem weights_driver_release {first space} {ctx last : Context}
    (old : WeightsStorage first ctx.kernel) (ran : (Driver.releaseUnheld space).run ctx = .ok ((),last)) :
    WeightsStorage first last.kernel ∧ WeightsFileFrame first ctx.kernel last.kernel := by
  obtain ⟨_,tree,back⟩ := driver_frame ran
  exact weights_storage_of_same old tree back

/-- A stack retry allocates zeroed pages strictly beyond the whole boot
image. It cannot alter the model's sparse page map. -/
theorem weights_grow {first k} (old : WeightsStorage first k) (sid start n perms kind) :
    let u := StackGrowth.grow k sid start n perms kind
    WeightsStorage first u ∧ WeightsFileFrame first k u := by
  unfold StackGrowth.grow
  split <;> try exact ⟨old,.refl _⟩
  refine ⟨⟨Nat.le_trans old.cursor (Nat.le_add_right _ _),old.contents⟩,
    ⟨rfl,rfl,fun _ => rfl,fun _ _ => rfl,?_⟩⟩
  intro p low off inside
  exact LinuxUserProofs.VM.read_clearPages_outside (k.backing.allocate n).2 k.backing.nextPage n p off inside
    (fun h => (Nat.not_le_of_lt (Nat.lt_of_lt_of_le low old.cursor)) h.1)

end ProvableZdr.Gate.Proof.Files
