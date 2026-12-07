import ProvableZdr.Gate.Proof.Sub.ChildExecPath.FileSync

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A file operation can synchronize other processes' file mappings. A child
still running the forked gate has no such regions and keeps its whole space. -/
structure ParentFileMemory (k u : KernelData) : Prop where
  pages : PageStep k u
  space : ∀ sid : AddressSpaceId, sid ≠ ⟨0⟩ → ∀ sp, k.space? sid = some sp → NoFileRegions sp → u.space? sid = some sp
  read : ∀ pb, ChildPage k pb → ∀ off < BackingStore.pageSize, u.backing.read pb off = k.backing.read pb off

namespace ParentFileMemory

theorem of_parent {k u} (held : ParentMemory k u) : ParentFileMemory k u :=
  ⟨held.pages,fun id apart _ found _ => (held.space id apart).trans found,held.read⟩

theorem refl (k : KernelData) : ParentFileMemory k k := of_parent (.refl _)

theorem trans {k m u} (a : ParentFileMemory k m) (b : ParentFileMemory m u) (alloc : PageAlloc k) :
    ParentFileMemory k u :=
  ⟨a.pages.trans b.pages, fun id other sp vm nf => b.space id other sp (a.space id other sp vm nf) nf,
    fun _ page off bound => (b.read _ (page.of_frame (a.pages alloc)) off bound).trans (a.read _ page off bound)⟩

abbrev fs_page {fs : FileSystem} {p : Nat} :=
  (privconst% ProvableZdr.Gate.Proof.Machine.PrefixCore ProvableZdr.Gate.Proof.fileSystem_pages_mem) (fs := fs) (p := p)
abbrev content_page {size : Nat} {pages : Std.TreeMap Nat BackingStore.PageId compare} {p : Nat} :=
  (privconst% ProvableZdr.Gate.Proof.Machine.PrefixCore ProvableZdr.Gate.Proof.fileContents_pages_mem) (size := size) (pages := pages) (p := p)

/-- Page origins follow the native hole-fill and region-sync cases in
`BssStep.fillHoles` and `BssStep.syncFile_step`. -/
private theorem holes (k : KernelData) (alloc : PageAlloc k) (file : FileId) (indices : List Nat) :
    ParentFileMemory k (k.fillHoles file indices) := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun u => ParentFileMemory k u) _ _ (.refl k)
  intro u prior idx _
  dsimp only
  cases hc : u.fileSystem.contents.get? file with
  | none => exact prior
  | some contents =>
    cases contents with
    | unknown _ => exact prior
    | known size pages =>
      dsimp only
      split
      · exact prior
      · refine prior.trans ⟨PageStep.of_frame ?_,fun _ _ _ found _ => found,?_⟩ alloc
        rotate_left
        · intro pb prot off hoff
          exact VM.read_clearPages_outside {u.backing with nextPage := u.backing.nextPage + 1}
            u.backing.nextPage 1 pb off hoff (by have := prot.allocated; omega)
        refine ⟨Nat.le_succ _, fun _ t h => ⟨t, h, rfl⟩, ?_,
          fun _ sp found q _ hit => .inl ⟨sp, q, found, hit⟩,
          fun addr _ page => .inl ⟨addr, page⟩⟩
        intro p mem
        rw [fs_page] at mem
        obtain ⟨id, cont, hcont, hp⟩ := mem
        simp only [KernelData.allocate, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hcont
        split at hcont
        · cases hcont
          rw [content_page] at hp
          obtain ⟨j, hj⟩ := hp
          simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hj
          split at hj
          · cases hj
            exact .inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
          · exact .inl (fs_page.mpr ⟨file, .known size pages, hc,
              content_page.mpr ⟨j, by simpa [Std.TreeMap.get?_eq_getElem?] using hj⟩⟩)
        · exact .inl (fs_page.mpr ⟨id, cont,
            by simpa [Std.TreeMap.get?_eq_getElem?] using hcont, hp⟩)

theorem sync (k : KernelData) (alloc : PageAlloc k) (file : FileId) : ParentFileMemory k (k.syncFile file) := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact .refl _
  · generalize fill : k.fillHoles file _ = mid
    obtain ⟨xs,eq⟩ : ∃ xs, k.fillHoles file xs = mid := ⟨_,fill⟩
    have hfh : ParentFileMemory k mid := eq ▸ holes k alloc file xs
    cases hc : mid.fileSystem.contents.get? file with
    | none => exact hfh
    | some contents =>
      cases contents with
      | unknown => exact hfh
      | known size pages =>
        dsimp only
        let mapFn : AddressSpaceId → AddressSpace → AddressSpace := fun _ space =>
          { space with
            pages := space.pages.map fun index data =>
              match (space.mapping? index).map AddressSpace.Mapping.kind with
              | some (.privateFile page) =>
                if page.file != file then data
                else if BackingStore.pageCount size ≤ page.index then
                  { backing := none, fileState := .file }
                else if data.fileState == .copy then data
                else { backing := pages.get? page.index, fileState := .file }
              | some (.sharedFile page _) =>
                if page.file != file then data
                else if BackingStore.pageCount size ≤ page.index then { data with backing := none }
                else { data with backing := pages.get? page.index }
              | _ => data }
        let out : KernelData := { mid with spaces := mid.spaces.map mapFn }
        have frame : PageFrame mid out := by
          refine ⟨Nat.le_refl _, fun _ t h => ⟨t, h, rfl⟩, fun _ mem => .inl mem, ?_, ?_⟩
          · intro id sp' found q p hit
            simp only [out, KernelData.space?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at found
            obtain ⟨sp, hsp, rfl⟩ := Option.map_eq_some_iff.mp found
            simp only [mapFn, Std.TreeMap.getElem?_map] at hit
            cases hq : sp.pages[q]? with
            | none => simp [hq] at hit
            | some d =>
              simp only [hq, Option.map_some, Option.bind_some] at hit
              cases hmk : (sp.mapping? q).map AddressSpace.Mapping.kind with
              | none =>
                simp only [hmk] at hit
                exact .inl ⟨sp, q, hsp, by rw [hq]; exact hit⟩
              | some kd =>
                cases kd with
                | privateAnonymous | sharedAnonymous | elfImage | other =>
                  simp only [hmk] at hit
                  exact .inl ⟨sp, q, hsp, by rw [hq]; exact hit⟩
                | privateFile pg =>
                  simp only [hmk] at hit
                  split at hit
                  · exact .inl ⟨sp, q, hsp, by rw [hq]; exact hit⟩
                  · split at hit
                    · cases hit
                    · split at hit
                      · exact .inl ⟨sp, q, hsp, by rw [hq]; exact hit⟩
                      · exact .inr (.inl (fs_page.mpr
                          ⟨file, .known size pages, hc, content_page.mpr ⟨pg.index, hit⟩⟩))
                | sharedFile pg _ =>
                  simp only [hmk] at hit
                  split at hit
                  · exact .inl ⟨sp, q, hsp, by rw [hq]; exact hit⟩
                  · split at hit
                    · cases hit
                    · exact .inr (.inl (fs_page.mpr
                        ⟨file, .known size pages, hc, content_page.mpr ⟨pg.index, hit⟩⟩))
          · rintro addr pb ⟨sp', m, hsp', hm', hback', hkind', hwr'⟩
            simp only [out, KernelData.space?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at hsp'
            obtain ⟨sp, hsp, rfl⟩ := Option.map_eq_some_iff.mp hsp'
            unfold AddressSpace.mappingAt? AddressSpace.mapping? at hm'
            simp only [mapFn, AddressSpace.region?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map,
              Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hm'
            obtain ⟨d', hd', ⟨start, rg⟩, hrg, rfl⟩ := hm'
            obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hd'
            have hrgk : rg.kind = .privateAnonymous := by
              unfold AddressSpace.Region.mapping at hkind'
              dsimp only at hkind'
              cases hk : rg.kind <;> rw [hk] at hkind' <;> simp [AddressSpace.BackingKind.advance] at hkind' ⊢
            have hreg : sp.region? (addr / BackingStore.pageSize) = some (start, rg) := by
              unfold AddressSpace.region?; exact hrg
            have hmk : (sp.mapping? (addr / BackingStore.pageSize)).map AddressSpace.Mapping.kind =
                some .privateAnonymous := by
              unfold AddressSpace.mapping? AddressSpace.Region.mapping
              simp [hd, hreg, hrgk, AddressSpace.BackingKind.advance, Std.TreeMap.get?_eq_getElem?]
            simp only [hmk] at hback'
            refine .inl ⟨addr, sp, rg.mapping (addr / BackingStore.pageSize - start) d, hsp, ?_, hback', hkind', hwr'⟩
            unfold AddressSpace.mappingAt? AddressSpace.mapping?
            simp [hd, hreg, Std.TreeMap.get?_eq_getElem?]
        refine ⟨hfh.pages.trans (.of_frame frame),?_,hfh.read⟩
        intro sid other sp old nf
        have same := sync_private_space old nf file
        unfold KernelData.syncFile at same
        dsimp only at same
        split at same
        · contradiction
        · rw [fill,hc] at same; exact same

end ParentFileMemory
end ProvableZdr.Gate.Proof.Sub.ChildExecPath
