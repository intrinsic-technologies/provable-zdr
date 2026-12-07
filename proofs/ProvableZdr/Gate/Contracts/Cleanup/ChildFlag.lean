import ProvableZdr.Gate.Proof.SegmentLayout
import LinuxUserProofs.Memory.Location

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Loader Control

private def flagBss : LoadSegment := ⟨6,0,0x408000,0,0x14c728,4096⟩

private theorem flag_segment (img : Loader.Image) : mapSegment Qemu.image img flagBss =
    mapFresh img 0x408000 333 flagBss.permissions [] .privateAnonymous false := by
  simp only [mapSegment,mapFile,mapBss,show ¬ pageStart flagBss.vaddr < flagBss.fileRegionEnd by decide,
    show flagBss.filesz < flagBss.memsz ∧ flagBss.fileRegionEnd < flagBss.bssEnd by decide, ↓reduceIte]
  rfl

set_option maxRecDepth 6000 in
private theorem boot_backing_zero {arg cfg choice} {m : AddressSpace.Mapping} {p off : Nat} (bound : off < BackingStore.pageSize)
    (mp : (Loader.image Qemu.image arg cfg choice).space.mappingAt? 0x44e000 = some m)
    (bp : m.backing = some p) : (Loader.image Qemu.image arg cfg choice).backing.read p off = 0 := by
  obtain ⟨d, page, db⟩ := VM.backingPage_page (show VM.backingPage (Loader.image Qemu.image arg cfg choice).space 0x44e000 = some p by
    simp [VM.backingPage, mp, bp])
  rw [Std.TreeMap.get?_eq_getElem?] at page
  let bss := flagBss
  let pre := Qemu.image.loads.take 5
  let tail := Qemu.image.loads.drop 6
  have split : Qemu.image.loads = pre ++ bss :: tail := rfl
  let img := pre.foldl (mapSegment Qemu.image) (VM.stackImage Qemu.image arg cfg choice)
  let mapped := mapFresh img 0x408000 333 bss.permissions [] .privateAnonymous false
  have load : mapSegment Qemu.image img bss = mapped := flag_segment img
  rw [VM.image_eq_stack] at page ⊢
  dsimp only at page ⊢
  rw [Qemu.foldl_unshifted,split,List.foldl_append,List.foldl_cons] at page ⊢
  change (tail.foldl (mapSegment Qemu.image) (mapSegment Qemu.image img bss)).space.pages[0x44e]? = some d at page
  change (tail.foldl (mapSegment Qemu.image) (mapSegment Qemu.image img bss)).backing.read p off = 0
  rw [load] at page ⊢
  have later : ∀ sg ∈ tail, sg.filesz ≤ sg.memsz ∧
      (0x44e * pageSize < pageStart sg.vaddr ∨ sg.bssEnd ≤ 0x44e * pageSize) := by decide +kernel
  rw [VM.foldl_page_eq _ _ _ _ later] at page
  let phys := img.backing.nextPage + 0x46
  have fresh : mapped.space.pages[0x44e]? = some ({backing := some phys} : AddressSpace.Page) := by
    dsimp only [mapped]; rw [VM.mapFresh_space]; unfold AddressSpace.mapPages
    rw [VM.mapRegion_pages _ _ _ _ (by decide), ite_eq_left (by decide)]
    rfl
  have dval := Option.some.inj (page.symm.trans fresh)
  rw [dval] at db
  change some phys = some p at db
  have peq := Option.some.inj db
  rw [← peq]
  have below : phys < mapped.backing.nextPage := by
    dsimp only [mapped]; rw [VM.mapFresh_nextPage]; exact Nat.add_lt_add_left (by decide : 70 < 333) _
  rw [VM.read_foldl_below _ _ _ _ _ bound below]
  apply VM.read_clearPages_inside _ _ _ _ _ bound
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (by decide : 70 < 333) _⟩

private theorem flag_mapping {h s} (layout : ImageLayout h s) :
    ∃ sp m p, s.external.space? ⟨0⟩ = some sp ∧ sp.mappingAt? 0x44e000 = some m ∧
      m.backing = some p ∧ m.permissions.allows .read = true := by
  have member : flagBss ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  obtain ⟨sp,m,p,vm,mp,back,perm,_⟩ := layout.segment member (show 0x46000 < flagBss.memsz by decide)
  exact ⟨sp,m,p,vm,mp,back,by rw [perm]; decide⟩

private theorem flag_read {s : KernelState} {t : Task} {sp : AddressSpace} {m : AddressSpace.Mapping} {p : Nat} {b : UInt8} (ht : s.external.task? pid1 = some t)
    (hs : s.external.space? t.space = some sp) (mp : sp.mappingAt? 0x44e000 = some m)
    (back : m.backing = some p) (allow : m.permissions.allows .read = true)
    (read : s.external.backing.read p 0 = b) : gateByte s 0x44e000 = some b := by
  simp [gateByte, ht, hs, AddressSpace.readByte?, AddressSpace.resolve, mp, back, allow,
    show AddressSpace.isUserAddress 0x44e000 = true by decide,
    show 0x44e000 % BackingStore.pageSize = 0 by decide, read]

private theorem flag_loaded {arg cfg choice s} (start : s = Loader.build P Qemu.image arg cfg choice pid1)
    (layout : ImageLayout [] s) : gateByte s 0x44e000 = some 0 := by
  obtain ⟨t,ht,_,sid,_⟩ := VM.build_task Qemu.image arg cfg choice pid1
  rw [← start] at ht
  obtain ⟨sp,m,bp,found,mp,back,allow⟩ := flag_mapping layout
  apply flag_read ht (sid ▸ found) mp back allow
  have imageSpace := VM.build_space P Qemu.image arg cfg choice pid1
  rw [← start] at imageSpace
  rw [← Option.some.inj (imageSpace.symm.trans found)] at mp
  rw [start, VM.build_backing]
  exact boot_backing_zero (by decide) mp back

/-- The zero is supplied by the ELF loader, for every accepted boot configuration. -/
theorem boot_child_flag_zero {b s} (loaded : sBoot installed gateElf b = some s) :
    gateByte s 0x44e000 = some 0 := by
  have layout := ImageLayout.boot loaded
  obtain ⟨arg,cfg,choice,_,start,_⟩ := layout.source
  exact flag_loaded (arg := arg) (cfg := cfg) (choice := choice) start layout

/-- The ELF loader clears the adjacent ACTIVE byte on the child flag's BSS page. -/
theorem boot_active_flag_zero {b s} (loaded : sBoot installed gateElf b = some s) :
    gateByte s 0x44e001 = some 0 := by
  have layout := ImageLayout.boot loaded
  obtain ⟨arg,cfg,choice,_,start,_⟩ := layout.source
  change s = Loader.build P Qemu.image arg cfg choice pid1 at start
  obtain ⟨t,ht,_,sid,_⟩ := VM.build_task Qemu.image arg cfg choice pid1
  rw [← start] at ht
  obtain ⟨sp,m,bp,found,mp,back,allow⟩ := flag_mapping layout
  have samePage : sp.mappingAt? 0x44e001 = some m := mp
  have read : s.external.backing.read bp 1 = 0 := by
    have imageSpace := VM.build_space P Qemu.image arg cfg choice pid1
    rw [← start] at imageSpace
    rw [← Option.some.inj (imageSpace.symm.trans found)] at mp
    rw [start,VM.build_backing]
    exact boot_backing_zero (by decide) mp back
  simp [gateByte, ht, sid, found, AddressSpace.readByte?, AddressSpace.resolve, samePage,
    back, allow, show AddressSpace.isUserAddress 0x44e001 = true by decide,
    show 0x44e001 % BackingStore.pageSize = 1 by decide, read]

end ProvableZdr.Gate.Proof.Cleanup
