import ProvableZdr.Gate.Proof.Machine.KernelFrame.Teardown
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Stores
import LinuxUserProofs.VM.UserCopy

/-!
# The page allocation bound across `execve`

Backing-page identities below `backing.nextPage` are allocated and never reused. Stores to user
memory only raise the bound (a copy-on-write repair allocates one page), and the release of a
departed task's resources keeps it: page collection discards contents, not identities.
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Stores to user memory never lower the allocation bound. -/
theorem stores_nextPage {k u : KernelData} (edits : KernelFrame.StoreEdits k u) :
    k.backing.nextPage ≤ u.backing.nextPage := by
  induction edits with
  | refl => exact Nat.le_refl _
  | @page k u id n copied =>
    unfold KernelData.copyFilePage at copied
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at copied
    obtain ⟨sp, _, ⟨mapping, b⟩, made, rfl⟩ := copied
    change k.backing.nextPage ≤ b.nextPage
    unfold AddressSpace.copyFilePage at made
    split at made
    · split at made
      · cases made
        exact Nat.le_add_right _ _
      · cases made
    · cases made
  | @backing k b space addr bytes _ written =>
    exact Nat.le_of_eq (VM.writeBytes_nextPage written).symm
  | trans _ _ a b => exact Nat.le_trans a b

/-- The release of a departed task's resources keeps the allocation bound. -/
theorem release_nextPage {k u : KernelData} {task : Task} {es : List Event} (free : VM.NoKvm k)
    (sockets : OnlyVsockSockets k) (ran : k.releaseDepartedE [task] = .ok (u, es)) :
    u.backing.nextPage = k.backing.nextPage := by
  have rules : KernelFrame.ReleaseRules k
      (fun g => VM.NoKvm g ∧ OnlyVsockSockets g ∧ g.backing.nextPage = k.backing.nextPage) := by
    constructor
    · intro g h id f
      exact ⟨⟨h.1.files, h.1.vms⟩, h.2.1, h.2.2⟩
    · intro g h time last eq
      rcases eq with rfl | rfl
      · exact ⟨⟨h.1.files, h.1.vms⟩, h.2.1, h.2.2⟩
      · exact ⟨⟨h.1.files, h.1.vms⟩, h.2.1, h.2.2⟩
    · rintro g fd h ⟨next, events⟩ one
      have kept := KernelFrame.release_checked_storage h.1 h.2.1 one
      exact ⟨kept.free, kept.sockets, (congrArg BackingStore.nextPage kept.backing).trans h.2.2⟩
    · rintro g fd h ⟨next, events⟩ one
      have kept := KernelFrame.release_file_storage h.1 h.2.1 one
      exact ⟨kept.free, kept.sockets, (congrArg BackingStore.nextPage kept.backing).trans h.2.2⟩
    · intro g h t sp ft fs _ _ _
      exact ⟨⟨h.1.files, h.1.vms⟩, h.2.1, h.2.2⟩
  exact (KernelFrame.release_fold rules ⟨free, sockets, rfl⟩ ran).2.2

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
