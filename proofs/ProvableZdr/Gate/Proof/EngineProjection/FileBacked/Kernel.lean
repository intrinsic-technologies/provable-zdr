import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Resident
import ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValidKernel
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Stores

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.KfFields.SpaceValid

theorem KernelLayout.valid {k} (h : KernelLayout k) : SpacesValid k := fun id sp row => (h.2 id sp row).good

theorem KernelLayout.modify {k} (h : KernelLayout k) (id : AddressSpaceId) (f : AddressSpace → AddressSpace)
    (keep : ∀ sp, k.space? id = some sp → LayoutFacts sp → LayoutFacts (f sp)) :
    KernelLayout (k.modifySpace id f) := by
  refine ⟨h.1,?_⟩
  intro j sp row
  rw [SpacesValid.space?_modifySpace] at row
  split at row
  · subst j
    obtain ⟨old,found,rfl⟩ := Option.map_eq_some_iff.mp row
    exact keep old found (h.2 id old found)
  · exact h.2 j sp row

theorem KernelLayout.unmap {k} (h : KernelLayout k) (id start count) :
    KernelLayout (k.unmapPages id start count) :=
  h.modify id _ (fun _ _ facts => facts.unmap start count)

theorem KernelLayout.fresh {k} (h : KernelLayout k) (id start count perm kind grows)
    (anon : AddressSpace.BackingKind.filePage? kind = none) :
    KernelLayout (k.mapFreshPages id start count perm kind grows) := by
  unfold KernelData.mapFreshPages KernelData.allocateZeroed KernelData.allocate
  exact KernelLayout.modify (k := {k with backing := _}) h id _
    (fun _ _ facts => facts.fresh _ _ _ _ _ _ anon)

theorem KernelLayout.copyPage {k u : KernelData} (h : KernelLayout k) {id page}
    (copy : k.copyFilePage id page = some u) : KernelLayout u := by
  have good := h.valid.copyFilePage copy
  unfold KernelData.copyFilePage at copy
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
  obtain ⟨sp,found,⟨m,b⟩,made,rfl⟩ := copy
  have present : m.backing.isSome = true := by
    unfold AddressSpace.copyFilePage at made
    repeat' split at made
    all_goals cases made
    rfl
  apply KernelLayout.modify (k := {k with backing := b}) h
  intro old was prior
  have row : (({k with backing := b} : KernelData).modifySpace id
      (·.setPage page (.ofMapping m))).space? id = some (old.setPage page (.ofMapping m)) := by
    rw [SpacesValid.space?_modifySpace,ite_eq_left rfl,was]; rfl
  refine ⟨good _ _ row,prior.bounds,?_⟩
  intro v d hit
  change (old.setPage page _).pages.get? v = some d at hit
  rw [setPage_get] at hit
  split at hit
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact present
  · exact prior.resident v d hit

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
