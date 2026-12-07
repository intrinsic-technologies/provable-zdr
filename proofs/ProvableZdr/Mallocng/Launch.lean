import ProvableZdr.Llama2c.Musl.Stdio.LaunchImage
import ProvableZdr.Mallocng.Layout

/-!
# The heap at launch

`HeapInv` for the empty heap in the state the loader builds for `runq`. The context, the
globals and the rest of `.bss` are zero (`LaunchImage.DataAtLaunch`). The size-class,
de Bruijn and count tables live in the read-only `PT_LOAD` (0x413000–0x415de8). This module
shows that segment's pages are readable and hold the file's bytes (`RodataAtLaunch`), the
read-only counterpart of `LaunchImage.dataAtLaunch`.
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86Proofs LinuxUser LinuxUser.Loader LinuxUserProofs LinuxUserProofs.VM
open LinuxUserPrelude (readExecutable LoadedWith)
open ProvableZdr.Llama2c (Range NumDisjoint AllInjective)

/-! ## Bytes a read-only mapping holds -/

/-- Byte `b` at address `a`, in a mapped page of the region at `f` (of `n` pages), readable, on a
backing page already allocated: the read-only counterpart of `ByteHeld`. -/
def RoHeld (img : Loader.Image) (f n a : Nat) (b : UInt8) : Prop :=
  ∃ r data bp, Owns img.space f r ∧ r.pageCount = n ∧ f ≤ a / BackingStore.pageSize ∧
    a / BackingStore.pageSize < f + n ∧ img.space.pages[a / BackingStore.pageSize]? = some data ∧
    data.backing = some bp ∧
    (r.mapping (a / BackingStore.pageSize - f) data).pagePermissions.read = true ∧
    bp < img.backing.nextPage ∧ img.backing.read bp (a % BackingStore.pageSize) = b

theorem RoHeld.mapping {img : Loader.Image} {f n a : Nat} {b : UInt8} (h : RoHeld img f n a b) :
    ∃ m, img.space.mappingAt? a = some m ∧ m.pagePermissions.read = true ∧
      Memory.byte img.space img.backing a = b := by
  obtain ⟨r, data, bp, hown, hn, hlo, hhi, hpage, hbp, hread, -, hb⟩ := h
  have hm : img.space.mappingAt? a = some (r.mapping (a / BackingStore.pageSize - f) data) :=
    mapping?_of_owns hown hlo (by omega) hpage
  refine ⟨_, hm, hread, ?_⟩
  rw [Memory.byte, Memory.location_of_mapping _ _ _ bp hm hbp]
  exact hb

theorem RoHeld.mapFresh_apart {img : Loader.Image} {f n a : Nat} {b : UInt8}
    (h : RoHeld img f n a b) (start pages : Nat) (permissions : AddressSpace.Permissions)
    (runs : List (Nat × List UInt8)) (kind : AddressSpace.BackingKind) (growsDown : Bool)
    (hapart : start / pageSize + pages ≤ f ∨ f + n ≤ start / pageSize) :
    RoHeld (mapFresh img start pages permissions runs kind growsDown) f n a b := by
  obtain ⟨r, data, bp, hown, rfl, hlo, hhi, hpage, hbp, hread, hlt, hb⟩ := h
  refine ⟨r, data, bp, ?_, rfl, hlo, hhi, ?_, hbp, hread, ?_, ?_⟩
  · rw [mapFresh_space]
    exact owns_mapRegion_apart hown _ _ _ (by simp only; omega)
  · rw [mapFresh_space]
    unfold AddressSpace.mapPages
    by_cases hc : pages = 0
    · rw [mapRegion_zero _ _ _ _ hc]
      exact hpage
    · rw [mapRegion_pages _ _ _ _ hc,
        ite_eq_right (by simp only [BackingStore.pageSize] at *; omega)]
      exact hpage
  · rw [mapFresh_nextPage]
    exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)
  · rw [read_mapFresh_below _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) hlt]
    exact hb

theorem roHeld_mapFresh (img : Loader.Image) (start pages : Nat)
    (permissions : AddressSpace.Permissions) (bytes : List UInt8) {a : Nat} {b : UInt8}
    (hstart : start % BackingStore.pageSize = 0) (hpages : 0 < pages) (hlo : start ≤ a)
    (hhi : a < start + pages * BackingStore.pageSize) (hread : permissions.read = true)
    (hin : a - start < bytes.length) (hb : bytes.getD (a - start) 0 = b) :
    RoHeld (mapFresh img start pages permissions [(0, bytes)] .elfImage false)
      (start / BackingStore.pageSize) pages a b := by
  have hj : (a / BackingStore.pageSize - start / BackingStore.pageSize) * BackingStore.pageSize +
      a % BackingStore.pageSize = a - start := by
    simp only [BackingStore.pageSize] at *; omega
  refine ⟨{ pageCount := pages, permissions, kind := .elfImage, growsDown := false },
    { backing := some (img.backing.nextPage +
      (a / BackingStore.pageSize - start / BackingStore.pageSize)) },
    img.backing.nextPage + (a / BackingStore.pageSize - start / BackingStore.pageSize),
    ?_, rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · rw [mapFresh_space]
    exact owns_mapRegion_new _ _ _ _ hpages
  · simp only [BackingStore.pageSize] at *; omega
  · simp only [BackingStore.pageSize] at *
    omega
  · rw [mapFresh_space]
    unfold AddressSpace.mapPages
    rw [mapRegion_pages _ _ _ _ (by simp only; omega), ite_eq_left]
    · rfl
    · simp only [Loader.pageSize, BackingStore.pageSize] at *
      omega
  · simp [AddressSpace.Region.mapping, AddressSpace.Mapping.pagePermissions,
      AddressSpace.BackingKind.advance, hread]
  · rw [mapFresh_nextPage]
    refine Nat.add_lt_add_left ?_ _
    simp only [BackingStore.pageSize] at *
    omega
  · rw [read_mapFresh_run _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) (by rw [hj]; exact hin), hj]
    exact hb

/-! ## The read-only segment of `runq` -/

private def roSegment : LoadSegment := ⟨4, 0x13000, 0x413000, 0x2de8, 0x2de8, 4096⟩
private def dataSegment : LoadSegment := ⟨6, 0x15fa0, 0x416fa0, 0x378, 0x1220, 4096⟩

private def fields (s : LoadSegment) := (s.flags, s.offset, s.vaddr, s.filesz, s.memsz, s.align)

private def headers (elf : Prelude.Bytes.Chunked) : Bool :=
  match readExecutable elf with
  | .error _ => false
  | .ok p => p.type == 2 && p.size == 107096 &&
      (p.loads.reverse.take 2).map fields == [fields dataSegment, fields roSegment]

private theorem headers_ok : headers Llama2c.Img.elfBytes = true := by decide +kernel

private theorem fields_inj {s t : LoadSegment} (h : fields s = fields t) : s = t := by
  cases s; cases t; simp only [fields, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h; subst h1 h2 h3 h4 h5 h6; rfl

private theorem program_ro {p : Executable} (read : readExecutable Llama2c.Img.elfBytes = .ok p) :
    p.type = 2 ∧ p.size = 107096 ∧ ∃ earlier, p.loads = earlier ++ [roSegment, dataSegment] := by
  have h := headers_ok
  unfold headers at h
  rw [read] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨ty, size⟩, last⟩ := h
  refine ⟨ty, size, ?_⟩
  match hr : p.loads.reverse with
  | [] => rw [hr] at last; simp at last
  | [_] => rw [hr] at last; simp at last
  | d :: r :: rest =>
    rw [hr] at last
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.cons.injEq,
      and_true] at last
    obtain ⟨hd, hro⟩ := last
    refine ⟨rest.reverse, ?_⟩
    rw [← List.reverse_reverse p.loads, hr, fields_inj hd, fields_inj hro]
    simp

/-- `runq` has no `PT_INTERP` (`Img.entryOf`), so the loader opens no interpreter for it. -/
private theorem static {p : Executable} (read : readExecutable Llama2c.Img.elfBytes = .ok p) :
    p.interpreterHeader = none := by
  have entry := Llama2c.Img.entryOf
  simp only [EntryOf, read, Bool.and_eq_true] at entry
  exact Option.isNone_iff_eq_none.mp entry.1.2

/-- The byte the read-only segment holds at address `a`: the file's byte at `a - 0x400000`. -/
noncomputable def romByte (a : Nat) : UInt8 :=
  UInt8.ofNat (Elf.ByteSource.readLE Llama2c.Img.elfBytes (a - 0x400000) 1)

private theorem ro_held {p : Executable} (read : readExecutable Llama2c.Img.elfBytes = .ok p)
    (size : p.size = 107096) (Z : Loader.Image) {a : Nat} (lo : 0x413000 ≤ a) (hi : a < 0x415de8) :
    RoHeld (mapSegment p Z (roSegment.shift 0)) 0x413 3 a (romByte a) := by
  have hseg : mapSegment p Z (roSegment.shift 0) =
      mapFresh Z 0x413000 3 (roSegment.shift 0).permissions
        [(0, fileBytes p (roSegment.shift 0))] .elfImage false := by
    unfold mapSegment mapBss
    rw [mapFile_eq, ite_eq_right (by decide), ite_eq_left (by decide)]
    rfl
  have hpresent : filePresent p (roSegment.shift 0) = 0x3000 := by
    unfold filePresent; rw [size]; decide
  rw [hseg]
  have := roHeld_mapFresh Z 0x413000 3 (roSegment.shift 0).permissions
    (fileBytes p (roSegment.shift 0)) (a := a) (b := romByte a) (by decide) (by decide) lo
    (by simp only [BackingStore.pageSize]; omega) (by decide)
    (by simp only [fileBytes, List.length_map, List.length_range, hpresent]; omega)
    (by
      simp only [fileBytes, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (show a - 0x413000 < filePresent p (roSegment.shift 0) by
          rw [hpresent]; omega), Option.map_some, Option.getD_some]
      have ho : fileStart (roSegment.shift 0) + (a - 0x413000) = a - 0x400000 := by
        change 0x13000 + (a - 0x413000) = _; omega
      rw [ho, mappedByte_of_readExecutable read]
      exact byte_of_readExecutable read _ (by rw [size]; omega))
  exact this

private theorem ro_after_data {p : Executable} (Y : Loader.Image) {a : Nat} {b : UInt8}
    (h : RoHeld Y 0x413 3 a b) : RoHeld (mapSegment p Y (dataSegment.shift 0)) 0x413 3 a b := by
  unfold mapSegment mapBss
  rw [mapFile_eq, ite_eq_left (by decide), ite_eq_left (by decide)]
  exact (h.mapFresh_apart _ _ _ _ _ _ (Or.inr (by decide))).mapFresh_apart _ _ _ _ _ _
    (Or.inr (by decide))

/-- **The read-only segment at launch**: its bytes are readable and hold the file's bytes. -/
structure RodataAtLaunch (k : KernelData) : Prop where
  access : ∀ (a : BitVec 64) (n : Nat), 0x413000 ≤ a.toNat → a.toNat + n ≤ 0x415de8 →
    Readable k a n
  byte : ∀ a : BitVec 64, 0x413000 ≤ a.toNat → a.toNat < 0x415de8 → memByte k a = romByte a.toNat
  /-- Distinct addresses resolve to distinct cells (the loader allocates fresh pages). -/
  inj : AllInjective k

theorem rodataAtLaunch {s : KernelState} {tid : Tid} {input : Input} {launch : Loader.Launch}
    (h : LoadedWith Spec.P Llama2c.Img.elfBytes input launch s tid) : RodataAtLaunch s.external := by
  obtain ⟨p, choice, read, _, loaded⟩ := h
  obtain ⟨ty, size, earlier, eq⟩ := program_ro read
  rw [load_ok_eq_build loaded (static read)]
  let k := (Loader.build Spec.P p input launch choice tid none).external
  have space : Memory.space k = (Loader.image p input launch choice none).space := by
    simp only [k, Memory.space, Linux.build_currentSpace, Option.getD_some]
  have backing : k.backing = (Loader.image p input launch choice none).backing := rfl
  have bias : Loader.bias p choice = 0 := bias_eq_zero (by rw [ty]; decide) choice
  have held : ∀ a, 0x413000 ≤ a → a < 0x415de8 →
      RoHeld (Loader.image p input launch choice none) 0x413 3 a (romByte a) := by
    intro a lo hi
    rw [image_eq_stack, eq, List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil,
      bias]
    exact ro_after_data _ (ro_held read size _ lo hi)
  constructor
  · intro a n lo hi
    have upper : a.toNat + n ≤ Memory.userLimit := by unfold Memory.userLimit; omega
    refine ⟨upper, fun i inside => ?_⟩
    obtain ⟨m, found, r, -⟩ := (held (a.toNat + i) (by omega) (by omega)).mapping
    exact ⟨m, space ▸ found, by
      simp [Machine.Platform.access, AddressSpace.Permissions.allows, r]⟩
  · intro a lo hi
    rw [memByte_kernel _ _ (by unfold Memory.userLimit; omega)]
    obtain ⟨m, found, -, hb⟩ := (held a.toNat lo hi).mapping
    change Memory.byte (Memory.space k) k.backing a.toNat = _
    rw [space, backing]; exact hb
  · intro x y _ _ different cell hx hy
    rw [space] at hx hy
    exact different (Linux.image_location_injective p input launch choice hx hy)

/-- The read-only bytes from `a`, as a load of `bits` reads them. -/
noncomputable def romLoad (a bits : Nat) : BitVec bits :=
  (List.range (bits / 8)).foldl (fun acc i =>
    acc ||| (BitVec.ofNat bits (romByte (a + i)).toNat <<< (8 * i))) 0

theorem RodataAtLaunch.load {k : KernelData} (h : RodataAtLaunch k) (a : BitVec 64) (bits : Nat)
    (lo : 0x413000 ≤ a.toNat) (hi : a.toNat + bits / 8 ≤ 0x415de8) :
    memLoad k a bits = romLoad a.toNat bits := by
  have step (i : Nat) (inside : i < bits / 8) :
      memByte k (a + BitVec.ofNat 64 i) = romByte (a.toNat + i) := by
    have eq := toNat_add_ofNat (a := a) (n := bits / 8) (by unfold Memory.userLimit; omega) inside
    rw [h.byte _ (eq ▸ (by omega)) (eq ▸ (by omega)), eq]
  unfold memLoad romLoad
  generalize hs : List.range (bits / 8) = xs
  have dom (i : Nat) (mem : i ∈ xs) : i < bits / 8 := List.mem_range.mp (hs ▸ mem)
  clear hs
  generalize (0 : BitVec bits) = acc
  induction xs generalizing acc with
  | nil => simp only [List.foldl_nil]
  | cons i rest ih =>
    simp only [List.foldl_cons, step i (dom i (.head _))]
    exact ih (fun j hj => dom j (.tail _ hj)) _

/-! ## The tables mallocng reads -/

theorem classes_rom : ∀ i, i < 48 →
    romLoad (0x413920 + 2 * i) 16 = (BitVec.ofNat 64 (sizeClass i)).setWidth 16 := by
  decide +kernel

theorem debruijn_rom : ∀ i, i < 32 →
    romLoad (0x4138c0 + i) 8 = (BitVec.ofNat 64 (debruijn32.getD i 0)).setWidth 8 := by
  decide +kernel

theorem medCnt_rom : ∀ i, i < 4 →
    romLoad (0x4138e0 + i) 8 = (BitVec.ofNat 64 (medCnt.getD i 0)).setWidth 8 := by
  decide +kernel

theorem smallCnt_rom : ∀ i, i < 27 →
    romLoad (0x4138f0 + i) 8 = (BitVec.ofNat 64 (smallCnt.getD i 0)).setWidth 8 := by
  decide +kernel

theorem rom_field {k : KernelData} (h : RodataAtLaunch k) {f : Field} {o : Nat}
    (hb : f.addr.toNat = o) (lo : 0x413000 ≤ o) (hi : o + f.width ≤ 0x415de8)
    (hv : romLoad o (8 * f.width) = f.value.setWidth (8 * f.width)) : f.Holds k := by
  refine ⟨h.access _ _ (by omega) (by omega), ?_⟩
  rw [h.load _ _ (by omega) (by omega), hb, hv]

theorem rodata_holds {k : KernelData} (h : RodataAtLaunch k) : ∀ f ∈ rodataFields, f.Holds k := by
  intro f hf
  unfold rodataFields at hf
  simp only [List.mem_append, List.mem_map, List.mem_range] at hf
  rcases hf with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
  · exact rom_field h (o := 0x413920 + 2 * i)
      (toNat_add_small (by unfold sizeClassesAddr; simp; omega)) (by omega) (by simp only; omega)
      (classes_rom i hi)
  · exact rom_field h (o := 0x4138c0 + i)
      (toNat_add_small (by unfold debruijnAddr; simp; omega)) (by omega) (by simp only; omega)
      (debruijn_rom i hi)
  · exact rom_field h (o := 0x4138e0 + i)
      (toNat_add_small (by unfold medCntAddr; simp; omega)) (by omega) (by simp only; omega)
      (medCnt_rom i hi)
  · exact rom_field h (o := 0x4138f0 + i)
      (toNat_add_small (by unfold smallCntAddr; simp; omega)) (by omega) (by simp only; omega)
      (smallCnt_rom i hi)

/-! ## The zeroed `.bss` -/

open ProvableZdr.Llama2c.Musl.Stdio.LaunchImage (DataAtLaunch dataAtLaunch initialLoad initialByte)

theorem initialLoad_zero {a bits : Nat} (h : 0x417318 ≤ a) : initialLoad a bits = 0 := by
  unfold initialLoad
  generalize List.range (bits / 8) = xs
  suffices ∀ acc : BitVec bits, acc = 0 → xs.foldl (fun acc i =>
      acc ||| (BitVec.ofNat bits (initialByte (a + i)).toNat <<< (8 * i))) acc = 0 from this 0 rfl
  induction xs with
  | nil => intro acc h; exact h
  | cons i rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    apply ih
    have : initialByte (a + i) = 0 := by unfold initialByte; exact ite_eq_right_iff.2 fun h => absurd h (by omega)
    rw [this, hacc]; simp

theorem zero_field {k : KernelData} (data : DataAtLaunch k) {f : Field} (hv : f.value = 0)
    (lo : 0x417318 ≤ f.addr.toNat) (hi : f.addr.toNat + f.width ≤ 0x418000) : f.Holds k := by
  refine ⟨(data.access _ _ (by omega) (by omega)).1, ?_⟩
  rw [data.load _ _ (by omega) (by omega), initialLoad_zero lo, hv]; simp

/-! ## The empty heap -/

/-- The heap before the first allocation: no area, meta, slot or region; the context zero; the
image's data pages `d`. -/
def emptyHeap (d : Nat := 0) : HeapState where
  ctx := ⟨0, 0, 0, 0, 0, 0, 0⟩
  areas := []
  metas := []
  frees := []
  rings := fun _ => []
  slots := []
  regions := []
  dataBase := d

theorem flatMap_nil_const (l : List Nat) : l.flatMap (fun _ => ([] : List (BitVec 64))) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

set_option linter.unusedSimpArgs false in
theorem emptyHeap_wf (E : HeapEnv) (d : Nat := 0) : HeapWF E (emptyHeap d) where
  init := Or.inl rfl
  empty := fun _ => ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  areaAligned := by simp [emptyHeap]
  areaRegion := by simp [emptyHeap]
  areasNodup := List.nodup_nil
  issued := by simp [emptyHeap, HeapState.metaAddrs, HeapState.freeAddrs]
  metasNodup := by simp [emptyHeap, HeapState.metaAddrs, HeapState.freeAddrs]
  availCount := by simp [emptyHeap, areaSlots]
  availMeta := by simp [emptyHeap]
  metaOk := by simp [emptyHeap]
  classBounds := by simp [emptyHeap]
  reuseSafe := by simp [emptyHeap]
  groupOk := by simp [emptyHeap]
  slotOk := by simp [emptyHeap]
  slotKeys := by simp [emptyHeap]
  ringClass := by simp [emptyHeap]
  ringLinked := by simp [emptyHeap]
  freeLinked := by simp [emptyHeap]
  ringsNodup := by
    unfold HeapState.ringed; simp only [emptyHeap]; rw [flatMap_nil_const]; exact List.nodup_nil
  ringTail := by simp [emptyHeap]
  ringPartial := by simp [emptyHeap]
  offRing := by simp [emptyHeap]
  reserve := by simp [emptyHeap]
  reserveAligned := by simp [emptyHeap]
  regionsCode := by simp [emptyHeap]
  brkOk := Or.inl rfl
  regionsDisjoint := by simp [emptyHeap]
  regionsLow := by simp [emptyHeap]
  regionsForeign := by simp [emptyHeap]
  regionsCtx := by simp [emptyHeap]
  allocsApart := by simp [emptyHeap, HeapState.allocs]
  allocsGroup := by simp [emptyHeap, HeapState.allocs]
  groupZone := by
    simp [emptyHeap, HeapState.groupZoneFields, HeapState.groupFields, HeapState.slotFields,
      HeapState.tailFields]
  headerExcl := by simp [emptyHeap]
  staticApart := by simp [emptyHeap]
  regionsPos := by simp [emptyHeap]
  regionsAboveZero := by simp [emptyHeap]
  regionsBelowTaskSize := by simp [emptyHeap]

theorem ctxFields_empty_zero {d : Nat} {f : Field} (hf : f ∈ (emptyHeap d).ctxFields) :
    f.value = 0 ∧ 0x417318 ≤ f.addr.toNat ∧ f.addr.toNat + f.width ≤ 0x418000 := by
  have key : ∀ off w, off + w ≤ 0x3a0 → 0x417318 ≤ (HeapState.ctxField off w 0).addr.toNat ∧
      (HeapState.ctxField off w 0).addr.toNat + (HeapState.ctxField off w 0).width ≤ 0x418000 := by
    intro off w h
    simp only [HeapState.ctxField]
    rw [toNat_add_small (by rw [ctxAddr_toNat]; omega), ctxAddr_toNat]; omega
  unfold HeapState.ctxFields at hf
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil,
    or_false] at hf
  rcases hf with ((h | h | h | h | h | h | h | h) | ⟨i, hi, rfl⟩) | h
  all_goals first
    | (subst h; exact ⟨rfl, key _ _ (by decide)⟩)
    | exact ⟨rfl, key _ _ (by omega)⟩

theorem foldl_max_ge (l : List Nat) (a x : Nat) (h : x ∈ l ∨ x ≤ a) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => rcases h with h | h
           · cases h
           · exact h
  | cons y l ih =>
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr (Nat.le_max_right _ _)
      · exact .inl h
    · exact .inr (Nat.le_trans h (Nat.le_max_left _ _))

/-- Every `PT_LOAD` segment of `runq` ends below 2^40 (checked against the ELF). -/
private def segEndsLow (elf : Prelude.Bytes.Chunked) : Bool :=
  match readExecutable elf with
  | .error _ => false
  | .ok p => decide ((p.loads.map fun segment => segment.vaddr + segment.memsz).foldl max 0 < 2 ^ 40)

private theorem segEndsLow_ok : segEndsLow Llama2c.Img.elfBytes = true := by decide +kernel

/-- The highest segment end of `runq`, where its program break starts. -/
private abbrev segEnd (p : Executable) : Nat :=
  (p.loads.map fun segment => segment.vaddr + segment.memsz).foldl max 0

/-- The loader's program break for `runq`: the highest segment end (no bias, and no `add64` wrap
since it ends below 2^40), page-aligned, a page further and at a random offset when randomized.
The model moved this computation into `Loader.initialProgramBreak`. -/
private theorem image_brk {p : Executable} (read : readExecutable Llama2c.Img.elfBytes = .ok p)
    (input : Input) (launch : Loader.Launch) (choice : Choice) :
    (Loader.image p input launch choice none).space.programBreak =
      ⟨if choice.randomizeBrk then Loader.pageAlign (segEnd p) + Loader.pageSize + choice.brkOffset
        else Loader.pageAlign (segEnd p),
       if choice.randomizeBrk then Loader.pageAlign (segEnd p) + Loader.pageSize + choice.brkOffset
        else Loader.pageAlign (segEnd p)⟩ := by
  obtain ⟨ty, -, -, -⟩ := program_ro read
  have low : segEnd p < 2 ^ 40 := by
    have hc := segEndsLow_ok
    unfold segEndsLow at hc
    rw [read] at hc
    simpa using hc
  have pie : p.isPie = false := by
    simp only [Executable.isPie, ty, Loader.ET_DYN]; decide
  have spie : p.isStaticPie = false := by simp only [Executable.isStaticPie, pie, Bool.false_and]
  have bias : Loader.bias p choice = 0 := by simp only [Loader.bias, pie, Bool.false_eq_true, ↓reduceIte]
  have send : Loader.add64 p.mappingEnd 0 = segEnd p := by
    have e : p.mappingEnd = segEnd p := by rw [segEnd, List.foldl_map]; rfl
    unfold Loader.add64 Loader.wordModulus
    rw [e]; omega
  simp only [Loader.image, Loader.Layout.image, Loader.initialProgramBreak, spie, bias, send,
    Bool.false_eq_true, ↓reduceIte]

/-- **The program break at launch**: past the last segment (so past 0), its start its current
value. -/
theorem brkAtLaunch {s : KernelState} {tid : Tid} {input : Input} {launch : Loader.Launch}
    (h : LoadedWith Spec.P Llama2c.Img.elfBytes input launch s tid) :
    ∀ sp, s.external.currentSpace? = some sp →
      0x419000 ≤ sp.programBreak.start ∧ sp.programBreak.start ≤ sp.programBreak.current ∧
        sp.programBreak.current % 4096 = 0 := by
  obtain ⟨p, choice, read, poss, loaded⟩ := h
  obtain ⟨-, -, earlier, eq⟩ := program_ro read
  rw [load_ok_eq_build loaded (static read)]
  intro sp hsp
  rw [Linux.build_currentSpace] at hsp
  cases hsp
  rw [image_brk read input launch choice]
  dsimp only
  refine ⟨?_, Nat.le_refl _, ?_⟩
  · have big : 0x416fa0 + 0x1220 ≤ segEnd p :=
      foldl_max_ge _ _ _ (.inl (by rw [eq]; simp [dataSegment]))
    have hpa : 0x419000 ≤ Loader.pageAlign (segEnd p) := by
      unfold Loader.pageAlign Loader.pageSize BackingStore.pageSize; omega
    split <;> omega
  · have al := poss.brkAligned
    simp only [Loader.pageAlign, Loader.pageSize, BackingStore.pageSize] at al ⊢
    split <;> omega

/-- **The program break at launch is below 2^63**: the last segment ends below 2^40 and the
random offset is below 1 GiB (`Choice.Possible.brkRange`). -/
theorem brkAtLaunch_lt {s : KernelState} {tid : Tid} {input : Input} {launch : Loader.Launch}
    (h : LoadedWith Spec.P Llama2c.Img.elfBytes input launch s tid) :
    ∀ sp, s.external.currentSpace? = some sp → sp.programBreak.current < 2 ^ 63 := by
  obtain ⟨p, choice, read, poss, loaded⟩ := h
  have low : segEnd p < 2 ^ 40 := by
    have hc := segEndsLow_ok
    unfold segEndsLow at hc
    rw [read] at hc
    simpa using hc
  rw [load_ok_eq_build loaded (static read)]
  intro sp hsp
  rw [Linux.build_currentSpace] at hsp
  cases hsp
  have rng := poss.brkRange
  rw [image_brk read input launch choice]
  dsimp only
  simp only [Loader.pageAlign, Loader.pageSize, BackingStore.pageSize] at low ⊢
  split <;> omega

/-- **The heap at launch**: the empty heap is well formed and realised by the loaded state, and
the state's address resolution is injective. -/
theorem heapInv_atLaunch {s : KernelState} {tid : Tid} {input : Input} {launch : Loader.Launch}
    (h : LoadedWith Spec.P Llama2c.Img.elfBytes input launch s tid) (E : HeapEnv)
    (hE : E.code = Llama2c.Img.image.code) (hF : RangesMapped s.external E.foreign) :
    HeapInv E s.external (emptyHeap (spaceDataPages (Memory.space s.external))) ∧
      AllInjective s.external := by
  have data := dataAtLaunch h
  have rod := rodataAtLaunch h
  refine ⟨⟨emptyHeap_wf E _, ⟨fun f hf => ?_, fun r hr => by simp [emptyHeap] at hr, ?_⟩,
    ⟨by simp [HeapState.dataPages, emptyHeap], by simp [emptyHeap], by simp [emptyHeap],
      hF, fun sp hs => ⟨(brkAtLaunch h sp hs).1, (brkAtLaunch h sp hs).2.1, brkAtLaunch_lt h sp hs,
        (brkAtLaunch h sp hs).2.2,
        by simp [emptyHeap]⟩⟩⟩, rod.inj⟩
  · unfold HeapState.fields at hf
    simp only [List.mem_append] at hf
    rcases hf with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
    · exact rodata_holds rod f h
    · unfold globalFields at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      all_goals exact zero_field data rfl (by decide) (by decide)
    · obtain ⟨hv, lo, hi⟩ := ctxFields_empty_zero h
      exact zero_field data hv lo hi
    all_goals simp [emptyHeap, HeapState.areaFields, HeapState.metaFields, HeapState.freeMetaFields,
      HeapState.groupFields, HeapState.slotFields, HeapState.tailFields] at h
  · rw [hE]
    exact data.access _ _ (by rw [ctxAddr_toNat]; omega) (by rw [ctxAddr_toNat]; unfold ctxSize; omega)

end ProvableZdr.Mallocng
