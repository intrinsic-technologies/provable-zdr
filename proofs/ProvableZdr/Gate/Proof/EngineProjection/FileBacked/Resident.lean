import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Extent
import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Sync
import ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValidBase

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.KfFields.SpaceValid

/-- Every stored PTE names a physical page. A protection change, including
PROT_NONE, leaves this property unchanged. -/
def Resident (sp : AddressSpace) : Prop :=
  ∀ (v : Nat) d, sp.pages[v]? = some d → d.backing.isSome = true

structure LayoutFacts (sp : AddressSpace) : Prop where
  good : Good sp
  bounds : RegionBounds sp
  resident : Resident sp

/-- The driver sweep cannot unmap an APIC page when the VM table is empty. -/
def memoryTables (k : KernelData) := (k.spaces,k.drivers.kvm.vms)

def KernelLayout (k : KernelData) : Prop :=
  k.drivers.kvm.vms = {} ∧ ∀ id sp, k.space? id = some sp → LayoutFacts sp

theorem Resident.backed {sp} (h : Resident sp) : Backed sp := by
  intro v m found
  unfold AddressSpace.mapping? at found
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at found
  obtain ⟨d,atPage,⟨key,r⟩,_,rfl⟩ := found
  obtain ⟨back,present⟩ := Option.isSome_iff_exists.mp (h v d atPage)
  simp [AddressSpace.Mapping.pastEnd,AddressSpace.Region.mapping,present]

theorem Resident.mapPages {sp} (h : Resident sp) (start backing count perm kind grows) :
    Resident (sp.mapPages start backing count perm kind grows) := by
  intro v d row
  change (sp.mapRegion _ _ _).pages.get? v = some d at row
  rw [LinuxUserProofs.Memory.Regions.mapRegion_page] at row
  split at row
  · cases row; rfl
  · exact h v d row

theorem Resident.unmap {sp} (h : Resident sp) (start count) : Resident (sp.unmapPages start count) := by
  intro v d row
  change (sp.unmapPages start count).pages.get? v = some d at row
  rw [LinuxUserProofs.Memory.Regions.unmapPages_page] at row
  split at row
  · exact h v d row
  · contradiction

theorem LayoutFacts.same {a b} (h : LayoutFacts a) (reg : b.regions = a.regions) (pg : b.pages = a.pages) :
    LayoutFacts b :=
  ⟨h.good.of_same reg pg,fun k r found => h.bounds k r (reg ▸ found),
    fun v p found => h.resident v p (pg ▸ found)⟩

theorem LayoutFacts.unmap {sp} (h : LayoutFacts sp) (start count) : LayoutFacts (sp.unmapPages start count) :=
  ⟨h.good.unmapPages start count,h.bounds.unmap start count,h.resident.unmap start count⟩

theorem LayoutFacts.fresh {sp} (h : LayoutFacts sp) (start backing count perm kind grows)
    (anon : AddressSpace.BackingKind.filePage? kind = none) :
    LayoutFacts (sp.mapPages start backing count perm kind grows) :=
  ⟨h.good.mapPages ..,h.bounds.mapRegion _ _ _ (fun _ found => by
    change kind.filePage? = some _ at found; rw [anon] at found; contradiction),h.resident.mapPages start backing count perm kind grows⟩

theorem KernelLayout.of_spaces {k u : KernelData} (h : KernelLayout k) (keep : memoryTables u = memoryTables k) :
    KernelLayout u := by
  have spaces : u.spaces = k.spaces := congrArg Prod.fst keep
  have vms : u.drivers.kvm.vms = k.drivers.kvm.vms := congrArg Prod.snd keep
  exact ⟨vms ▸ h.1,fun id sp found => h.2 id sp (by simpa only [KernelData.space?,spaces] using found)⟩

theorem KernelLayout.task {s : KernelState} (h : KernelLayout s.external) (tid : Tid) : TaskBacked s tid :=
  fun t sp _ row => (h.2 _ sp row).resident.backed

private theorem residentImage (l : Loader.Layout) (exe input choice backing file interpreter) :
    Resident (l.image exe input choice backing file interpreter).space := by
  have fresh {img : Loader.Image} (old : Resident img.space) (start pages perm runs kind grows) :
      Resident (Loader.mapFresh img start pages perm runs kind grows).space := old.mapPages _ _ _ _ _ _
  have segment {e : Loader.Executable} {img : Loader.Image} (old : Resident img.space) (seg : Loader.LoadSegment) :
      Resident (Loader.mapSegment e img seg).space := by
    have mapped : Resident (Loader.mapFile e img seg).space := by
      unfold Loader.mapFile; dsimp only; split <;> first | exact fresh old _ _ _ _ _ _ | exact old
    unfold Loader.mapSegment Loader.mapBss
    split <;> first | exact fresh mapped _ _ _ _ _ _ | exact mapped
  have fold {e : Loader.Executable} (xs : List Loader.LoadSegment) (f : Loader.LoadSegment → Loader.LoadSegment)
      {img : Loader.Image} (old : Resident img.space) :
      Resident (xs.foldl (fun a x => Loader.mapSegment e a (f x)) img).space := by
    induction xs generalizing img with
    | nil => exact old
    | cons x rest ih => exact ih (segment old (f x))
  have empty : Resident ({ backing } : Loader.Image).space := by intro _ _ hit; exact nomatch hit
  cases interpreter with
  | none =>
    unfold Loader.Layout.image
    dsimp only
    intro v d row
    exact fold exe.loads _ (fresh empty _ _ _ _ _ _) v d row
  | some i =>
    unfold Loader.Layout.image
    dsimp only
    intro v d row
    exact fold i.elf.loads _ (fold exe.loads _ (fresh empty _ _ _ _ _ _)) v d row

theorem kernelAtLaunch {gate b req weights run loaded} (launch : runqLaunch gate b req weights run loaded) :
    KernelLayout loaded.external := by
  obtain ⟨exe,ch,read,_,started⟩ := launch.2.1.loaded
  obtain rfl := VM.load_ok_eq_build started (LinuxLemmas.engineElf_static _ read)
  refine ⟨rfl,?_⟩
  intro id sp found
  change ((∅ : Std.TreeMap AddressSpaceId AddressSpace).insert ⟨0⟩ _)[id]? = some sp at found
  rw [Std.TreeMap.getElem?_insert] at found
  split at found
  · cases found
    refine ⟨image_good ..,?_,residentImage _ _ _ _ _ _ _⟩
    intro k r atKey p hit
    have absent := (privconst% LinuxUserProofs.VM.FileWriteLaunch LinuxUserProofs.VM.noFile_image)
      exe _ _ ch atKey
    rw [absent] at hit
    contradiction
  · contradiction

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
