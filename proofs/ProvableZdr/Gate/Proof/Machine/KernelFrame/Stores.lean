import ProvableZdr.Gate.Proof.Machine.ChildWalk

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- Kernel writes first copy individual file pages, then install the bytes in the backing
store. A fault can leave a prefix of the attempted copies. -/
inductive StoreEdits : KernelData → KernelData → Prop where
  | refl (k) : StoreEdits k k
  | page {k u : KernelData} {id n} : k.copyFilePage id n = some u → StoreEdits k u
  | backing {k : KernelData} {b : BackingStore} {space addr bytes} :
      k.currentSpace? = some space → space.writeBytes k.backing addr bytes = some b →
      StoreEdits k {k with backing := b}
  | trans {k v u} : StoreEdits k v → StoreEdits v u → StoreEdits k u

namespace StoreEdits
theorem pages (k : KernelData) (id : AddressSpaceId) (addr n : Nat) :
    StoreEdits k (k.copyFilePages id addr n) := by
  have loop (g : KernelData) (p count : Nat) : StoreEdits g (KernelData.copyFilePages.go id g p count) := by
    induction count generalizing g p with
    | zero => exact .refl _
    | succ n ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | exact .refl _ | split
      apply StoreEdits.trans _ (ih _ _)
      cases copied : g.copyFilePage id p with
      | none => exact .refl _
      | some u => exact page copied
  unfold KernelData.copyFilePages
  split <;> first | exact .refl _ | exact loop _ _ _

theorem copy {k u : KernelData} {addr bytes} (copied : k.copyToUser addr bytes = some u) : StoreEdits k u := by
  unfold KernelData.copyToUser at copied
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copied
  obtain ⟨t, _, _, found, _, written, rfl⟩ := copied
  exact (pages k t.space addr bytes.length).trans (.backing found written)

theorem failedStore (k : KernelData) (addr n : Nat) : StoreEdits k (k.failedStore addr n) := by
  unfold KernelData.failedStore
  repeat' first | exact .refl _ | split | dsimp only
  apply List.foldlRecOn (motive := StoreEdits k) _ _ (.refl _)
  intro g prior index _
  cases copied : g.copyFilePage _ index with
  | none => exact prior
  | some u => exact prior.trans (page copied)

end StoreEdits
end ProvableZdr.Gate.Proof.KernelFrame
