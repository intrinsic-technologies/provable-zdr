import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Resident

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate LinuxUser Sub.KfFields.SpaceValid

theorem LayoutFacts.split {sp} (h : LayoutFacts sp) (v : Nat) : LayoutFacts (sp.splitAt v) := by
  refine ⟨h.good.splitAt v,?_,?_⟩
  · intro k r found
    unfold AddressSpace.splitAt at found
    cases reg : sp.region? v with
    | none => exact h.bounds k r (by simpa only [reg] using found)
    | some entry =>
      obtain ⟨left,old⟩ := entry
      simp only [reg] at found
      split at found
      · exact h.bounds k r found
      · obtain ⟨mem,lo,hi⟩ := LinuxUserProofs.Memory.Regions.region?_eq_some _ _ _ reg
        have bound := h.bounds left old (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem)
        dsimp only at lo hi
        rw [Std.TreeMap.getElem?_insert] at found
        split at found
        · cases found; exact bound.slice _ _ (by omega)
        · rw [Std.TreeMap.getElem?_insert] at found
          split at found
          · cases found; exact bound.slice _ _ (by omega)
          · exact h.bounds k r found
  · intro q p atPage
    apply h.resident q p
    unfold AddressSpace.splitAt at atPage
    split at atPage <;> first | exact atPage | split at atPage <;> exact atPage

theorem LayoutFacts.splitRange {sp} (h : LayoutFacts sp) (start count : Nat) :
    LayoutFacts (sp.splitRange start count) := by
  unfold AddressSpace.splitRange
  split <;> first | exact h | exact (h.split _).split _

private theorem mapFlags {sp} (h : LayoutFacts sp) (f : Nat → AddressSpace.Region → AddressSpace.Region)
    (size : ∀ k r, (f k r).pageCount = r.pageCount) (kind : ∀ k r, (f k r).kind = r.kind)
    (down : ∀ k r, (f k r).growsDown = r.growsDown) :
    LayoutFacts ({sp with regions := sp.regions.map f} : AddressSpace) := by
  refine ⟨h.good.mapRegions f size (fun k r => congrArg _ (kind k r)),?_,h.resident⟩
  intro k r row p file
  change (sp.regions.map f)[k]? = some r at row
  rw [Std.TreeMap.getElem?_map] at row
  obtain ⟨old,atKey,rfl⟩ := Option.map_eq_some_iff.mp row
  rw [kind] at file
  simpa only [down,size] using h.bounds k old atKey p file

theorem LayoutFacts.modifyFlags {sp} (h : LayoutFacts sp) (start count : Nat)
    (f : AddressSpace.Region → AddressSpace.Region) (size : ∀ r, (f r).pageCount = r.pageCount)
    (kind : ∀ r, (f r).kind = r.kind) (down : ∀ r, (f r).growsDown = r.growsDown) :
    LayoutFacts (sp.modifyRegions start count f) := by
  unfold AddressSpace.modifyRegions
  dsimp only
  split
  · exact h
  · apply mapFlags
    · split <;> split <;> first | exact h | exact h.split _ | exact (h.split _).split _
    · intro k r; split <;> first | exact size r | rfl
    · intro k r; split <;> first | exact kind r | rfl
    · intro k r; split <;> first | exact down r | rfl

theorem LayoutFacts.protect {sp} (h : LayoutFacts sp) (start count perms) :
    LayoutFacts (sp.protectPages start count perms) :=
  h.modifyFlags _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem LayoutFacts.lock {sp} (h : LayoutFacts sp) (start count locked) :
    LayoutFacts (sp.lockPages start count locked) :=
  h.modifyFlags _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
