import ProvableZdr.Gate.Proof.Sub.ReadParts.ReadFrameAt

namespace ProvableZdr.Gate.Proof.ReadParts
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86Proofs

private theorem readByte?_of_pages {sp : AddressSpace} {b b' : BackingStore}
    {acc : AddressSpace.Access} {x : Nat}
    (same : ∀ p, VM.backingPage sp x = some p → ∀ off < BackingStore.pageSize,
      b'.read p off = b.read p off) :
    sp.readByte? b' acc x = sp.readByte? b acc x := by
  unfold AddressSpace.readByte? AddressSpace.resolve
  cases hm : sp.mappingAt? x with
  | none => rfl
  | some m =>
    cases hb : m.backing with
    | none => simp [hb]
    | some p =>
      have eq := same p (by simp [VM.backingPage, hm, hb]) (x % BackingStore.pageSize)
        (Nat.mod_lt _ (by simp [BackingStore.pageSize]))
      simp [hb, eq]

/-- File bytes of a load segment lie outside the BSS pages: only the writable segments overlap
nothing they load from the file. -/
private theorem loaded_page_not_bss {seg : Loader.LoadSegment} (member : seg ∈ Qemu.image.loads)
    {off : Nat} (file : off < seg.filesz) {a : Nat} (bss : Pid1BssAddress a) :
    a / BackingStore.pageSize ≠ (seg.vaddr + off) / BackingStore.pageSize := by
  obtain ⟨lo, hi⟩ := bss
  simp only [Qemu.image, List.mem_cons, List.not_mem_nil, or_false] at member
  simp only [BackingStore.pageSize]
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only at file ⊢; omega)

theorem images_of_krel {h : List Edge} {e : Edge} {w} {buf count : Nat}
    (inv : Invariant installed h e.before w)
    (rel : KRel buf count e.before.external e.after.external) :
    Control.ImageLayout (h ++ [e]) e.after := by
  have m := inv.endpoint.refined.machine
  obtain ⟨arg, cfg, choice, vm, boot, atVM, bound, map⟩ := m.images.source
  have pagesOf := m.backingPages vm atVM
  refine ⟨?_, arg, cfg, choice, vm, ?_, ?_, rel.bss.nextPage ▸ bound, ?_⟩
  · intro t lookup
    obtain ⟨t0, found, _⟩ := inv.endpoint.pid1Process.task
    obtain ⟨t', found', hsp, _⟩ := rel.bss.pid1Meta t0 found
    obtain rfl := Option.some.inj (found'.symm.trans lookup)
    rw [hsp]
    exact m.images.taskSpace t0 found
  · cases h <;> exact boot
  · simpa only [KernelData.space?, rel.bss.spaces] using atVM
  · intro seg member off within
    obtain ⟨maps, bytes⟩ := map seg member off within
    refine ⟨maps, fun ro file => ?_⟩
    rw [← bytes ro file]
    apply readByte?_of_pages
    intro p hp off' hoff
    apply rel.extra.bssPages p _ off' hoff
    intro sp hsp a ha hbp
    obtain rfl := Option.some.inj (hsp.symm.trans atVM)
    have la : LinuxUserProofs.Memory.location sp a = some (p, a % BackingStore.pageSize) := by
      rw [VM.location_eq_backingPage, hbp]; rfl
    have lx : LinuxUserProofs.Memory.location sp (seg.vaddr + off) =
        some (p, (seg.vaddr + off) % BackingStore.pageSize) := by
      rw [VM.location_eq_backingPage, hp]; rfl
    exact loaded_page_not_bss member file ha
      (pagesOf.unique _ _ p (VM.location_backing_page la) (VM.location_backing_page lx))

/-- The scalar read can update BSS backing bytes. Its address-space
mappings, allocation counter, and file-system frame preserve both privacy properties. -/
theorem read_private {s u : KernelState} {h buf count} (old : Control.MachineControl h s)
    (rel : KRel buf count s.external u.external) : Control.PrivateBacking u ∧ Control.PrivateWrites u.external := by
  refine ⟨old.backingPages.of_frame (by simp only [KernelData.space?,rel.bss.spaces])
    (Nat.le_of_eq rel.bss.nextPage.symm),?_,?_⟩
  · simpa only [KernelData.space?,rel.bss.spaces] using old.privateWrites.anonymous
  · simpa only [KernelData.space?,rel.bss.spaces,rel.bss.fileSystem] using old.privateWrites.disjoint

end ProvableZdr.Gate.Proof.ReadParts
