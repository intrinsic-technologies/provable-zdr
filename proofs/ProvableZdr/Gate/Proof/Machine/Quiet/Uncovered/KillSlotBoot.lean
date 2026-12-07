import ProvableZdr.Gate.Contracts.Attempt.Private
import ProvableZdr.Gate.Contracts.Cleanup.ChildFlag

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Loader Control

private def slotBss : LoadSegment := ⟨6,0,0x408000,0,0x14c728,4096⟩

set_option maxRecDepth 6000 in
private theorem boot_backing_zero (j : Fin 8) {arg cfg choice} {m : AddressSpace.Mapping} {p : Nat}
    (mp : (Loader.image Qemu.image arg cfg choice).space.mappingAt? (0x451098 + j.val) = some m)
    (bp : m.backing = some p) : (Loader.image Qemu.image arg cfg choice).backing.read p (0x98 + j.val) = 0 := by
  obtain ⟨d, page, db⟩ := VM.backingPage_page (show VM.backingPage (Loader.image Qemu.image arg cfg choice).space (0x451098 + j.val) = some p by
    simp [VM.backingPage, mp, bp])
  have pageIndex : ∀ k : Fin 8, (0x451098 + k.val) / BackingStore.pageSize = 0x451 := by decide
  rw [Std.TreeMap.get?_eq_getElem?] at page
  rw [pageIndex j] at page
  let bss := slotBss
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
  change (tail.foldl (mapSegment Qemu.image) (mapSegment Qemu.image img bss)).space.pages[0x451]? = some d at page
  change (tail.foldl (mapSegment Qemu.image) (mapSegment Qemu.image img bss)).backing.read p (0x98 + j.val) = 0
  rw [load] at page ⊢
  have later : ∀ sg ∈ tail, sg.filesz ≤ sg.memsz ∧
      (0x451 * pageSize < pageStart sg.vaddr ∨ sg.bssEnd ≤ 0x451 * pageSize) := by decide +kernel
  rw [VM.foldl_page_eq _ _ _ _ later] at page
  let phys := img.backing.nextPage + 0x49
  have fresh : mapped.space.pages[0x451]? = some ({backing := some phys} : AddressSpace.Page) := by
    dsimp only [mapped]; rw [VM.mapFresh_space]; unfold AddressSpace.mapPages
    rw [VM.mapRegion_pages _ _ _ _ (by decide), ite_eq_left (by decide)]
    rfl
  have dval := Option.some.inj (page.symm.trans fresh)
  rw [dval] at db
  change some phys = some p at db
  have peq := Option.some.inj db
  rw [← peq]
  have below : phys < mapped.backing.nextPage := by
    dsimp only [mapped]; rw [VM.mapFresh_nextPage]; exact Nat.add_lt_add_left (by decide : 73 < 333) _
  rw [VM.read_foldl_below _ _ _ _ _ (by change 0x98 + j.val < 4096; omega) below]
  apply VM.read_clearPages_inside _ _ _ _ _ (by change 0x98 + j.val < 4096; omega)
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (by decide : 73 < 333) _⟩

private theorem slot_mapping (j : Fin 8) {h s} (layout : ImageLayout h s) :
    ∃ sp m p, s.external.space? ⟨0⟩ = some sp ∧ sp.mappingAt? (0x451098 + j.val) = some m ∧
      m.backing = some p ∧ m.permissions.allows .read = true := by
  have member : slotBss ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have lt : 0x49098 + j.val < slotBss.memsz := by change 0x49098 + j.val < 0x14c728; omega
  obtain ⟨sp,m,p,vm,mp,back,perm,_⟩ := layout.segment member lt
  exact ⟨sp,m,p,vm,by simpa [slotBss,← Nat.add_assoc] using mp,back,by rw [perm]; decide⟩

private theorem slot_read (j : Fin 8) {s : KernelState} {t : Task} {sp : AddressSpace} {m : AddressSpace.Mapping} {p : Nat} {b : UInt8} (ht : s.external.task? pid1 = some t)
    (hs : s.external.space? t.space = some sp) (mp : sp.mappingAt? (0x451098 + j.val) = some m)
    (back : m.backing = some p) (allow : m.permissions.allows .read = true)
    (read : s.external.backing.read p (0x98 + j.val) = b) : gateByte s (0x451098 + j.val) = some b := by
  have ua : ∀ k : Fin 8, AddressSpace.isUserAddress (0x451098 + k.val) = true := by decide
  have off : ∀ k : Fin 8, (0x451098 + k.val) % BackingStore.pageSize = 0x98 + k.val := by decide
  simp [gateByte, ht, hs, AddressSpace.readByte?, AddressSpace.resolve, mp, back, allow,
    ua j, off j, read]

private theorem slot_loaded (j : Fin 8) {arg cfg choice s} (start : s = Loader.build P Qemu.image arg cfg choice pid1)
    (layout : ImageLayout [] s) : gateByte s (0x451098 + j.val) = some 0 := by
  obtain ⟨t,ht,_,sid,_⟩ := VM.build_task Qemu.image arg cfg choice pid1
  rw [← start] at ht
  obtain ⟨sp,m,bp,found,mp,back,allow⟩ := slot_mapping j layout
  apply slot_read j ht (sid ▸ found) mp back allow
  have imageSpace := VM.build_space P Qemu.image arg cfg choice pid1
  rw [← start] at imageSpace
  rw [← Option.some.inj (imageSpace.symm.trans found)] at mp
  rw [start, VM.build_backing]
  exact boot_backing_zero j mp back

/-- All eight bytes of the saved child PID start at zero in the loader's anonymous BSS. -/
theorem boot_slot_zero {b s} (loaded : sBoot installed gateElf b = some s) :
    ∀ n < 8, Control.gateByte s (0x451098 + n) = some 0 := by
  intro n small
  have layout := ImageLayout.boot loaded
  obtain ⟨arg,cfg,choice,_,start,_⟩ := layout.source
  exact slot_loaded ⟨n,small⟩ (arg := arg) (cfg := cfg) (choice := choice) start layout

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
