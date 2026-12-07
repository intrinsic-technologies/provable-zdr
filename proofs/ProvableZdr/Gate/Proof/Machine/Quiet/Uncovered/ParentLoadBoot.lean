import ProvableZdr.Gate.Contracts.Boot.RecordPrefix
import ProvableZdr.Gate.Proof.ReceiveWeightsWord

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Loader Control

private def tagBss : LoadSegment := ⟨6,0,0x408000,0,0x14c728,4096⟩

set_option maxRecDepth 6000 in
private theorem scalar_page_zero {arg cfg choice} {a : Nat} (pg : a / BackingStore.pageSize = 0x551) {m : AddressSpace.Mapping} {p : Nat}
    (mp : (Loader.image Qemu.image arg cfg choice).space.mappingAt? a = some m)
    (bp : m.backing = some p) : (Loader.image Qemu.image arg cfg choice).backing.read p (a % BackingStore.pageSize) = 0 := by
  obtain ⟨d, page, db⟩ := VM.backingPage_page (show VM.backingPage (Loader.image Qemu.image arg cfg choice).space a = some p by
    simp [VM.backingPage, mp, bp])
  rw [pg, Std.TreeMap.get?_eq_getElem?] at page
  let bss := tagBss
  let pre := Qemu.image.loads.take 5
  let tail := Qemu.image.loads.drop 6
  have split : Qemu.image.loads = pre ++ bss :: tail := rfl
  let img := pre.foldl (mapSegment Qemu.image) (VM.stackImage Qemu.image arg cfg choice)
  let mapped := mapFresh img 0x408000 333 bss.permissions [] .privateAnonymous false
  have load : mapSegment Qemu.image img bss = mapped :=
    (privconst% ProvableZdr.Gate.Contracts.Cleanup.ChildFlag ProvableZdr.Gate.Proof.Cleanup.flag_segment) img
  rw [VM.image_eq_stack] at page ⊢
  dsimp only at page ⊢
  rw [Qemu.foldl_unshifted,split,List.foldl_append,List.foldl_cons] at page ⊢
  change (tail.foldl (mapSegment Qemu.image) (mapSegment Qemu.image img bss)).space.pages[0x551]? = some d at page
  change (tail.foldl (mapSegment Qemu.image) (mapSegment Qemu.image img bss)).backing.read p (a % BackingStore.pageSize) = 0
  rw [load] at page ⊢
  have later : ∀ sg ∈ tail, sg.filesz ≤ sg.memsz ∧
      (0x551 * pageSize < pageStart sg.vaddr ∨ sg.bssEnd ≤ 0x551 * pageSize) := by decide +kernel
  rw [VM.foldl_page_eq _ _ _ _ later] at page
  let phys := img.backing.nextPage + 0x149
  have fresh : mapped.space.pages[0x551]? = some ({backing := some phys} : AddressSpace.Page) := by
    dsimp only [mapped]; rw [VM.mapFresh_space]; unfold AddressSpace.mapPages
    rw [VM.mapRegion_pages _ _ _ _ (by decide), ite_eq_left (by decide)]
    rfl
  have dval := Option.some.inj (page.symm.trans fresh)
  rw [dval] at db
  change some phys = some p at db
  have peq := Option.some.inj db
  rw [← peq]
  have below : phys < mapped.backing.nextPage := by
    dsimp only [mapped]; rw [VM.mapFresh_nextPage]; exact Nat.add_lt_add_left (by decide : 329 < 333) _
  rw [VM.read_foldl_below _ _ _ _ _ (Nat.mod_lt _ (by decide)) below]
  apply VM.read_clearPages_inside _ _ _ _ _ (Nat.mod_lt _ (by decide))
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (by decide : 329 < 333) _⟩

/-- The ELF loader clears the page containing both the request counter and
the chunk index. Read each byte through PID 1's actual BSS mapping. -/
theorem loaded_scalar_page {b s a} (loaded : sBoot installed gateElf b = some s)
    (lo : 0x551000 ≤ a) (hi : a < 0x552000) : gateByte s a = some 0 := by
  have layout := ImageLayout.boot loaded
  obtain ⟨arg,cfg,choice,_,start,_⟩ := layout.source
  change s = Loader.build P Qemu.image arg cfg choice pid1 at start
  have member : tagBss ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  let off := a - 0x408000
  have pos : tagBss.vaddr + off = a := by change 0x408000 + (a - 0x408000) = a; omega
  have bound : off < tagBss.memsz := by change a - 0x408000 < 0x14c728; omega
  obtain ⟨sp,m,p,space,mp,back,perm,_⟩ := layout.segment member bound
  rw [pos] at mp
  obtain ⟨t,task,_,sid,_⟩ := VM.build_task Qemu.image arg cfg choice pid1
  rw [←start] at task
  have imageSpace := VM.build_space P Qemu.image arg cfg choice pid1
  rw [←start] at imageSpace
  have pg : a / BackingStore.pageSize = 0x551 := by change a / 4096 = 0x551; omega
  have mp0 := mp
  rw [←Option.some.inj (imageSpace.symm.trans space)] at mp0
  have zero := scalar_page_zero pg mp0 back
  have read : s.external.backing.read p (a % BackingStore.pageSize) = 0 := by
    rw [start,VM.build_backing]; exact zero
  have user : AddressSpace.isUserAddress a = true := by
    change decide (a < 2^47-4096) = true; exact decide_eq_true (by omega)
  have allow : m.permissions.allows .read = true := by rw [perm]; decide
  simp [gateByte,task,sid,space,AddressSpace.readByte?,AddressSpace.resolve,mp,back,allow,user,read]

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
