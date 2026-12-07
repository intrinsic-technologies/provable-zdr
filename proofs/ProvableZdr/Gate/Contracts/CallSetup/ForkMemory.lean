import ProvableZdr.Gate.Contracts.CallSetup.LiveFrames
import LinuxUserProofs.Process.MappingFrame
import LinuxUserProofs.Memory.Location

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs

private def KeepsAllocated (old new : BackingStore) : Prop :=
  old.nextPage ≤ new.nextPage ∧ ∀ p < old.nextPage, ∀ off < BackingStore.pageSize,
    new.read p off = old.read p off

private theorem copyFresh {old store : BackingStore} (kept : KeepsAllocated old store)
    (source : Nat) (wipe : Bool) : KeepsAllocated old
      (if wipe then (store.allocate 1).2.clearPages store.nextPage 1
        else (store.allocate 1).2.copyPage source store.nextPage) := by
  cases wipe
  · refine ⟨Nat.le_trans kept.1 (Nat.le_succ _),?_⟩
    intro p hp off ho
    simp only [Bool.false_eq_true, ↓reduceIte]
    have page : (p * BackingStore.pageSize + off) / BackingStore.pageSize = p :=
      LinuxUserProofs.Memory.pageOf_eq_of_lt _ _ ho
    rw [LinuxUserProofs.Memory.read_copyPage,page,
      ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le hp kept.1))]
    exact kept.2 p hp off ho
  · refine ⟨Nat.le_trans kept.1 (Nat.le_succ _),?_⟩
    intro p hp off ho
    simp only [↓reduceIte]
    rw [LinuxUserProofs.Memory.read_clearPages,ite_eq_left (Or.inl ?_)]
    · exact kept.2 p hp off ho
    · have bound := Nat.lt_of_lt_of_le hp kept.1
      simp only [BackingStore.pageSize] at ho ⊢
      omega

/-- Fork's concrete address-space duplication copies or clears fresh pages.
All bytes in every previously allocated page retain their old values. -/
theorem fork_preserves_allocated (space : AddressSpace) (old : BackingStore) :
    old.nextPage ≤ (space.duplicate old).2.nextPage ∧
      ∀ p < old.nextPage, ∀ off < BackingStore.pageSize,
        (space.duplicate old).2.read p off = old.read p off := by
  change KeepsAllocated old (space.duplicate old).2
  unfold AddressSpace.duplicate
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  apply List.foldlRecOn (motive := fun x : AddressSpace × BackingStore => KeepsAllocated old x.2)
  · exact ⟨Nat.le_refl _,fun _ _ _ _ => rfl⟩
  · rintro ⟨child,store⟩ good ⟨page,data⟩ _
    cases region : space.region? page with
    | none => simpa [region] using good
    | some regionPair =>
      obtain ⟨_,r⟩ := regionPair
      cases source : data.backing with
      | none => simpa [region,source] using good
      | some bp =>
        cases kind : r.kind <;> cases origin : data.fileState <;>
          first | simpa [region,source,kind,origin] using good
                | simpa [region,source,kind,origin,BackingStore.allocate] using copyFresh good bp r.wipeOnFork

/-- Every virtual read in the reached parent's space has the same value
after the backing store has been extended by fork duplication. -/
theorem fork_parent_read {h s} (m : Control.MachineControl h s) {space : AddressSpace}
    (mapped : s.external.space? ⟨0⟩ = some space) (addr : Nat) :
    space.readByte? (space.duplicate s.external.backing).2 .read addr =
      space.readByte? s.external.backing .read addr := by
  unfold AddressSpace.readByte?
  cases res : space.resolve addr with
  | none => rfl
  | some cell =>
    rcases cell with ⟨mapping,page,off⟩
    have loc : LinuxUserProofs.Memory.location space addr = some (page,off) := by
      simp [LinuxUserProofs.Memory.location,res]
    have old := (m.backingPages space mapped).allocated _ _ (VM.location_backing_page loc)
    have value := (fork_preserves_allocated space s.external.backing).2 page old off
      (LinuxUserProofs.Memory.location_offset space addr page off loc)
    simp [value]

/-- Transport the actual eight watched bytes when a fork keeps the parent's
address space and gives the copied backing store to the joint machine. -/
theorem fork_parent_slot {h s u f} (m : Control.MachineControl h s) (old : SlotSaved s f)
    {parent after : Task} (found : s.external.task? pid1 = some parent)
    (kept : u.external.task? pid1 = some after)
    {space : AddressSpace} (source : s.external.space? ⟨0⟩ = some space)
    (target : u.external.space? after.space = some space)
    (backing : u.external.backing = (space.duplicate s.external.backing).2) : SlotSaved u f := by
  have home := m.images.taskSpace parent found
  intro j hj
  have byte := old j hj
  unfold Control.gateByte at byte ⊢
  simp only [found,kept,bind,Option.bind,home,source,target,backing] at byte ⊢
  simpa only [fork_parent_read m source] using byte

end ProvableZdr.Gate.Proof.CallSetup
