import LinuxUserProofs.VM.LoadStack
import LinuxUserProofs.VM.LoadFiles
import LinuxUserProofs.VM.StackGrowth
import ProvableZdr.Gate.Contracts.Boot.Image

namespace ProvableZdr.Gate.Proof.Control
open Spec Spec.Gate LinuxUser LinuxUserProofs Loader

/-- Virtual provenance and physical separation are independent facts. The latter
covers every inode and follows allocation identities even if a file grows. -/
structure PrivateWrites (k : KernelData) : Prop where
  anonymous : ∀ space, k.space? ⟨0⟩ = some space → ∀ a m, space.mappingAt? a = some m →
    m.permissions.write = true → m.kind = .privateAnonymous
  disjoint : ∀ space, k.space? ⟨0⟩ = some space → ∀ a m bp, space.mappingAt? a = some m →
    m.permissions.write = true → m.backing = some bp → bp ∉ k.fileSystem.pages

private def WritableRegions (space : AddressSpace) : Prop :=
  ∀ {i : Nat} {r : AddressSpace.Region}, space.regions[i]? = some r → r.permissions.write = true → r.kind = .privateAnonymous

private theorem partWritable {r part : AddressSpace.Region} {first start count i : Nat}
    (safe : r.permissions.write = true → r.kind = .privateAnonymous)
    (mem : (i,part) ∈ r.outside first start count) :
    part.permissions.write = true → part.kind = .privateAnonymous := by
  by_cases far : first + r.pageCount ≤ start ∨ start + count ≤ first
  · simp [AddressSpace.Region.outside, far] at mem
    exact mem.2 ▸ safe
  · simp [AddressSpace.Region.outside, far] at mem
    rcases mem with l | r'
    · rw [l.2.2]
      intro written
      simp [AddressSpace.Region.slice, safe written, AddressSpace.BackingKind.advance]
    · rw [r'.2.2]
      intro written
      simp [AddressSpace.Region.slice, safe written, AddressSpace.BackingKind.advance]

private theorem freshWritable {im : Loader.Image} (prior : WritableRegions im.space)
    (start pages : Nat) (perm : AddressSpace.Permissions) (runs : List (Nat × List UInt8))
    (kind : AddressSpace.BackingKind) (down : Bool) (safe : perm.write = true → kind = .privateAnonymous) :
    WritableRegions (mapFresh im start pages perm runs kind down).space := by
  rw [VM.mapFresh_space]
  intro i r found
  unfold AddressSpace.mapPages at found
  by_cases zero : pages = 0
  · rw [VM.mapRegion_zero _ _ _ _ zero] at found
    exact prior found
  · rw [VM.mapRegion_regions _ _ _ _ zero, Std.TreeMap.getElem?_insert] at found
    split at found
    · cases found; exact safe
    · rcases VM.getElem?_foldl_insert _ _ found with mem | absent
      · obtain ⟨⟨_, old⟩, oldFound, part⟩ := List.mem_flatMap.mp mem
        exact partWritable (prior (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp oldFound)) part
      · simp at absent

private theorem imageWritable (arg : Loader.Input) (config : Launch) (choice : Choice) :
    WritableRegions (Loader.image Qemu.image arg config choice).space := by
  have stack : WritableRegions (VM.stackImage Qemu.image arg config choice).space :=
    freshWritable (by intro _ _ found; contradiction) _ _ _ _ _ _ fun _ => rfl
  have advance (im : Loader.Image) (seg : LoadSegment) (mem : seg ∈ Qemu.image.loads)
      (prior : WritableRegions im.space) : WritableRegions (mapSegment Qemu.image im seg).space := by
    have safe : seg.permissions.write = false ∨ seg.fileRegionEnd = pageStart seg.vaddr := by
      simp only [Qemu.image,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with h | h | h | h | h | h | h | h | h | h | h | h <;> subst seg <;> decide +kernel
    have file : WritableRegions (mapFile Qemu.image im seg).space := by
      rw [VM.mapFile_eq]
      split
      · rename_i nonempty
        apply freshWritable prior
        intro w
        rcases safe with zero | empty
        · rw [zero] at w; contradiction
        · omega
      · exact @prior
    unfold mapSegment mapBss
    split
    · intro i r lookup
      exact freshWritable (im := mapFile Qemu.image im seg) @file _ _ _ _ .privateAnonymous false (fun _ => rfl) lookup
    · exact @file
  have fold (segs : List LoadSegment) (im : Loader.Image) (sub : ∀ seg ∈ segs, seg ∈ Qemu.image.loads)
      (safe : WritableRegions im.space) : WritableRegions (segs.foldl (mapSegment Qemu.image) im).space := by
    induction segs generalizing im with
    | nil => exact @safe
    | cons seg tail ih =>
      exact ih _ (fun t ht => sub t (List.mem_cons_of_mem _ ht)) (advance _ _ (sub _ List.mem_cons_self) @safe)
  intro i r lookup
  rw [VM.image_eq_stack, Qemu.foldl_unshifted] at lookup
  exact fold Qemu.image.loads _ (fun _ h => h) @stack lookup

private theorem writableMapping {space : AddressSpace} (safe : WritableRegions space) {a m}
    (lookup : space.mappingAt? a = some m) (write : m.permissions.write = true) : m.kind = .privateAnonymous := by
  unfold AddressSpace.mappingAt? AddressSpace.mapping? at lookup
  cases hp : space.pages.get? (a / BackingStore.pageSize) with
  | none => simp [hp,-Std.TreeMap.get?_eq_getElem?] at lookup
  | some d =>
    cases hr : space.region? (a / BackingStore.pageSize) with
    | none => simp [hp,hr,-Std.TreeMap.get?_eq_getElem?] at lookup
    | some pair =>
      obtain ⟨f,r⟩ := pair
      simp [hp,hr,-Std.TreeMap.get?_eq_getElem?] at lookup
      subst m
      simp [AddressSpace.Region.mapping,safe (VM.region_mem_of_lookup hr) write,AddressSpace.BackingKind.advance]

/-- All resident pages in PID 1's loaded image are disjoint from the inherited filesystem. -/
def ParentBackingDisjoint (k : KernelData) : Prop :=
  ∀ sp, k.space? ⟨0⟩ = some sp → ∀ a m pb, sp.mappingAt? a = some m →
    m.backing = some pb → pb ∉ k.fileSystem.pages

private theorem loadedPrivate {arg cfg choice s} (h : Loader.load P Qemu.image arg cfg choice pid1 = .ok s) :
    PrivateWrites s.external ∧ ParentBackingDisjoint s.external := by
    have inherited := VM.inherited_pages_allocated_of_load h
    rw [VM.load_ok_eq_build h Qemu.image_static]
    have apart : ParentBackingDisjoint (Loader.build P Qemu.image arg cfg choice pid1).external := by
      intro space vm a m bp lookup back file
      cases Option.some.inj ((VM.build_space P Qemu.image arg cfg choice pid1).symm.trans vm)
      have sel : VM.backingPage (Loader.image Qemu.image arg cfg choice).space a = some bp := by simp [VM.backingPage,lookup,back]
      obtain ⟨d,page,mem⟩ := VM.backingPage_page sel
      apply (VM.image_inherited_backing Qemu.image arg cfg choice).2 (a / BackingStore.pageSize) bp
        (of_decide_eq_true (List.all_eq_true.mp inherited bp file))
      simp [← Std.TreeMap.get?_eq_getElem?,page,mem]
    refine ⟨⟨?_, fun sp vm a m pb found _ back => apart sp vm a m pb found back⟩, apart⟩
    intro space vm a m lookup write
    cases Option.some.inj ((VM.build_space P Qemu.image arg cfg choice pid1).symm.trans vm)
    exact writableMapping (imageWritable arg cfg choice) lookup write

theorem PrivateWrites.boot {b s} (loaded : sBoot installed gateElf b = some s) : PrivateWrites s.external := by
  unfold sBoot at loaded
  rw [Qemu.read_image] at loaded
  exact (loadedPrivate (LinuxLemmas.loadInit_ok (LinuxLemmas.loadInit_ok_of_some loaded))).1

theorem ParentBackingDisjoint.boot {b s} (loaded : sBoot installed gateElf b = some s) :
    ParentBackingDisjoint s.external := by
  unfold sBoot at loaded
  rw [Qemu.read_image] at loaded
  exact (loadedPrivate (LinuxLemmas.loadInit_ok (LinuxLemmas.loadInit_ok_of_some loaded))).2

end ProvableZdr.Gate.Proof.Control
