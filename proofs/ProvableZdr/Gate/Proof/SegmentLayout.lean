import LinuxUserProofs.VM.LoadArgs
import ProvableZdr.Gate.Proof.ImageLayout
import ProvableZdr.Gate.Proof.ScrubProgress

namespace ProvableZdr.Gate.Proof.Control
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Loader

private def kind (seg : LoadSegment) : AddressSpace.BackingKind :=
  if seg.filesz = 0 then .privateAnonymous else .elfImage

private def runs (seg : LoadSegment) : List (Nat × List UInt8) :=
  if seg.filesz = 0 then [] else [(0, VM.fileBytes Qemu.image seg)]

private def region (seg : LoadSegment) : AddressSpace.Region :=
  { pageCount := (seg.bssEnd - seg.vaddr) / pageSize, permissions := seg.permissions, kind := kind seg }

/-- Every measured PT_LOAD is page aligned and consists wholly of either
file bytes or anonymous BSS. The loader installs one run of fresh pages. -/
private theorem normalized {seg : LoadSegment} (member : seg ∈ Qemu.image.loads) (img : Loader.Image) :
    mapSegment Qemu.image img seg =
      mapFresh img seg.vaddr (region seg).pageCount seg.permissions (runs seg) (kind seg) false := by
  simp only [Qemu.image, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h <;> subst seg <;> rfl

private theorem bounds {seg : LoadSegment} (member : seg ∈ Qemu.image.loads) :
    seg.vaddr % pageSize = 0 ∧ seg.vaddr + seg.memsz ≤ seg.bssEnd ∧
    seg.vaddr + (region seg).pageCount * pageSize = seg.bssEnd ∧
    seg.filesz ≤ seg.memsz ∧ seg.filesz ≤ VM.filePresent Qemu.image seg ∧
    VM.fileStart seg = seg.offset ∧ pageStart seg.vaddr = seg.vaddr := by
  simp only [Qemu.image, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h <;> subst seg <;> decide +kernel

private theorem ordered : Qemu.image.loads.Pairwise (fun x y => x.bssEnd ≤ y.vaddr) := by decide +kernel

/-- A byte of any measured segment has a live backing page and the permissions
from the ELF. Its file portion reads exactly the corresponding ELF byte. -/
private def Placed (seg : LoadSegment) (off : Nat) (space : AddressSpace) (backing : BackingStore) : Prop :=
  ∃ m bp, space.mappingAt? (seg.vaddr + off) = some m ∧ m.backing = some bp ∧
    m.permissions = seg.permissions ∧ bp < backing.nextPage ∧
    (off < seg.filesz → backing.read bp ((seg.vaddr + off) % pageSize) = Qemu.image.byte (seg.offset + off))

private theorem afterSegment {seg : LoadSegment} (member : seg ∈ Qemu.image.loads)
    (tail : List LoadSegment) (img : Loader.Image)
    (later : ∀ t ∈ tail, t ∈ Qemu.image.loads ∧ seg.bssEnd ≤ t.vaddr)
    (off : Nat) (within : off < seg.memsz) :
    let result := tail.foldl (mapSegment Qemu.image) (mapSegment Qemu.image img seg)
    Placed seg off result.space result.backing := by
  obtain ⟨align, «ends», rounded, _, present, fileOffset, _⟩ := bounds member
  let a := seg.vaddr + off
  let page := a / pageSize
  let first := seg.vaddr / pageSize
  let bp := img.backing.nextPage + (page - first)
  let mapped := mapSegment Qemu.image img seg
  let result := tail.foldl (mapSegment Qemu.image) mapped
  have lo : first ≤ page := Nat.div_le_div_right (Nat.le_add_right _ _)
  have hi : page < first + (region seg).pageCount := by
    dsimp [page, a, first]
    simp only [Loader.pageSize, BackingStore.pageSize] at *
    omega
  have count : 0 < (region seg).pageCount := by omega
  have own : VM.Owns mapped.space first (region seg) := by
    dsimp [mapped]
    rw [normalized member, VM.mapFresh_space]
    exact VM.owns_mapRegion_new _ _ _ _ count
  let data : AddressSpace.Page := {backing := some bp}
  have initialPage : mapped.space.pages[page]? = some data := by
    dsimp [mapped]
    rw [normalized member, VM.mapFresh_space]
    unfold AddressSpace.mapPages
    change (img.space.mapRegion first (region seg) (fun j => {backing := some (img.backing.nextPage + j)})).pages[page]? = some data
    rw [VM.mapRegion_pages _ _ _ _ (Nat.ne_of_gt count), ite_eq_left ⟨lo,hi⟩]
  have allocated : bp < mapped.backing.nextPage := by
    dsimp [mapped]
    rw [normalized member, VM.mapFresh_nextPage]
    change img.backing.nextPage + (page - first) < img.backing.nextPage + (region seg).pageCount
    exact Nat.add_lt_add_left (by omega) _
  have held : VM.PageHeld mapped first (region seg) page := ⟨own, lo, hi, data, bp, initialPage, rfl, allocated⟩
  have finalHeld : VM.PageHeld result first (region seg) page := by
    apply VM.PageHeld.foldl _ _ _ _ held
    intro im t memberT prior
    obtain ⟨mem, above⟩ := later t memberT
    apply prior.mapSegment_apart (bounds mem).2.2.2.1
    right; right
    rw [(bounds mem).2.2.2.2.2.2]
    dsimp [first]
    simp only [Loader.pageSize, BackingStore.pageSize] at *
    omega
  have finalPage : result.space.pages[page]? = some data := by
    rw [show result.space.pages[page]? = mapped.space.pages[page]? from
      VM.foldl_page_eq Qemu.image tail mapped page (by
        intro t ht
        obtain ⟨mem, above⟩ := later t ht
        refine ⟨(bounds mem).2.2.2.1, .inl ?_⟩
        rw [(bounds mem).2.2.2.2.2.2]
        dsimp [page, a]; simp only [Loader.pageSize, BackingStore.pageSize] at *; omega)]
    exact initialPage
  have stillAllocated : bp < result.backing.nextPage := by
    obtain ⟨_, _, _, d, p, lookup, value, below⟩ := finalHeld
    cases Option.some.inj (finalPage.symm.trans lookup)
    cases Option.some.inj value
    exact below
  refine ⟨_, bp, VM.mapping?_of_owns finalHeld.1 lo hi finalPage, rfl, rfl, stillAllocated, ?_⟩
  intro file
  change (tail.foldl (mapSegment Qemu.image) mapped).backing.read bp (a % pageSize) = _
  refine (VM.read_foldl_below Qemu.image tail mapped bp (a % pageSize)
    (Nat.mod_lt _ (by decide)) allocated).trans ?_
  dsimp [mapped]
  rw [normalized member]
  have pos : seg.filesz ≠ 0 := by omega
  simp only [runs, ite_eq_right pos]
  have linear : (page - first) * BackingStore.pageSize + a % pageSize = off := by
    dsimp [first,page,a]; simp only [Loader.pageSize, BackingStore.pageSize] at *; omega
  have len : off < (VM.fileBytes Qemu.image seg).length := by
    simp only [VM.fileBytes, List.length_map, List.length_range]
    omega
  have read := VM.read_mapFresh_run img seg.vaddr (region seg).pageCount seg.permissions
    (VM.fileBytes Qemu.image seg) (kind seg) false (page-first) (a % pageSize)
    (Nat.mod_lt _ (by decide)) (by rw [linear]; exact len)
  rw [linear] at read
  refine read.trans ?_
  simp only [VM.fileBytes, List.getD_eq_getElem?_getD, List.getElem?_map, fileOffset,
    List.getElem?_range (Nat.lt_of_lt_of_le file present), Option.map_some, Option.getD_some]
  exact congrFun Qemu.image_mappedByte _

private theorem buildPlaced {seg : LoadSegment} (member : seg ∈ Qemu.image.loads)
    (arg : Loader.Input) (config : Launch) (choice : Choice) (off : Nat) (within : off < seg.memsz) :
    let im := Loader.image Qemu.image arg config choice
    Placed seg off im.space im.backing := by
  obtain ⟨pre, tail, split⟩ := List.append_of_mem member
  have later : ∀ t ∈ tail, t ∈ Qemu.image.loads ∧ seg.bssEnd ≤ t.vaddr := by
    have sorted := ordered
    rw [split, List.pairwise_append, List.pairwise_cons] at sorted
    intro t mem
    exact ⟨split ▸ List.mem_append_right _ (List.mem_cons_of_mem _ mem), sorted.2.1.1 t mem⟩
  rw [VM.image_eq_stack]
  dsimp only
  rw [Qemu.foldl_unshifted, split, List.foldl_append, List.foldl_cons]
  exact afterSegment member tail _ later off within

/-- The resident page, its ELF permissions, and the frozen file bytes of
each immutable segment, at the current endpoint. -/
theorem ImageLayout.segment {h s} (layout : ImageLayout h s) {seg : LoadSegment}
    (member : seg ∈ Qemu.image.loads) {off : Nat} (within : off < seg.memsz) :
    ∃ space m bp, s.external.space? ⟨0⟩ = some space ∧
      space.mappingAt? (seg.vaddr + off) = some m ∧ m.backing = some bp ∧
      m.permissions = seg.permissions ∧ bp < s.external.backing.nextPage ∧
      (seg.permissions.write = false → off < seg.filesz →
        space.readByte? s.external.backing .read (seg.vaddr + off) = some (Qemu.image.byte (seg.offset + off))) := by
  obtain ⟨arg, config, choice, space, _, found, reserve, same⟩ := layout.source
  obtain ⟨m, bp, start, back, perms, allocated, value⟩ := buildPlaced member arg config choice off within
  obtain ⟨maps, bytes⟩ := same seg member off within
  refine ⟨space,m,bp,found,maps.trans start,back,perms,Nat.lt_of_lt_of_le allocated reserve,?_⟩
  intro ro file
  rw [bytes ro file]
  have reads : seg.permissions.allows .read = true := by
    simp only [Qemu.image, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h | h | h | h | h | h | h <;> subst seg <;> rfl
  simp [AddressSpace.readByte?, AddressSpace.resolve, start, back, perms, reads]
  exact value file

/-- Fixed RW gate BSS, including the gate_phase stack, at any selected or
parked gate address. This also supplies readback across a scrub page boundary. -/
theorem ImageLayout.gateBssReadable {h s t} (layout : ImageLayout h s)
    (found : s.external.task? pid1 = some t) {addr : Nat}
    (lo : 0x408000 ≤ addr) (hi : addr < 0x408000 + 0x14c728) :
    (gateByte s addr).isSome = true := by
  let bss : LoadSegment := ⟨6,0,0x408000,0,0x14c728,4096⟩
  have member : bss ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have offset : addr - 0x408000 < bss.memsz := by change _ < 0x14c728; omega
  obtain ⟨space,m,bp,vm,mapped,back,perms,_,_⟩ := layout.segment member offset
  have eq : bss.vaddr + (addr - 0x408000) = addr := by change 0x408000 + _ = _; omega
  rw [eq] at mapped
  have user : AddressSpace.isUserAddress addr = true := by
    change decide (addr < 2^47 - 4096) = true
    exact decide_eq_true (by omega)
  simp [gateByte,found,layout.taskSpace t found,vm,user,AddressSpace.readByte?,AddressSpace.resolve,
    mapped,back,perms,bss,LoadSegment.permissions,AddressSpace.Permissions.allows,PF_R,PF_W,PF_X]

end ProvableZdr.Gate.Proof.Control
