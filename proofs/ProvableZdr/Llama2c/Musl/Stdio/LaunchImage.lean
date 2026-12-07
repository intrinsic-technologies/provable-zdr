import ProvableZdr.Llama2c.Img.Load
import ProvableZdr.Linux.LoaderImage
import ProvableZdr.Llama2c.Basic.Common

/-! The final PT_LOAD of the frozen runq file, including its zero-filled tail. -/
namespace ProvableZdr.Llama2c.Musl.Stdio.LaunchImage

open X86 X86.Machine X86Proofs LinuxUser LinuxUser.Loader LinuxUserProofs LinuxUserProofs.VM
open LinuxUserPrelude (readExecutable LoadedWith)

private def dataSegment : LoadSegment := ⟨6, 0x15fa0, 0x416fa0, 0x378, 0x1220, 4096⟩
private def fields (s : LoadSegment) := (s.flags, s.offset, s.vaddr, s.filesz, s.memsz, s.align)

private def headers (elf : Prelude.Bytes.Chunked) : Bool :=
  match readExecutable elf with
  | .error _ => false
  | .ok p => p.type == 2 && p.size == 107096 &&
      p.loads.getLast?.map fields == some (fields dataSegment)

private theorem headers_ok : headers Img.elfBytes = true := by decide +kernel

private theorem program_data {p : Executable} (read : readExecutable Img.elfBytes = .ok p) :
    p.type = 2 ∧ p.size = 107096 ∧ ∃ earlier, p.loads = earlier ++ [dataSegment] := by
  have h := headers_ok
  unfold headers at h
  rw [read] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨ty, size⟩, last⟩ := h
  obtain ⟨s, hs, eq⟩ := Option.map_eq_some_iff.mp last
  have equal : s = dataSegment := by
    cases s
    simpa [fields, dataSegment] using eq
  exact ⟨ty, size, List.getLast?_eq_some_iff.mp (equal ▸ hs)⟩

private def rwPerm : AddressSpace.Permissions := ⟨true, true, false⟩
private def bytes (p : Executable) : List UInt8 :=
  (List.range 0x1318).map fun i => p.byte (0x15000 + i)
private def filePages (p : Executable) (base : Loader.Image) : Loader.Image :=
  mapFresh base 0x416000 2 rwPerm [(0, bytes p)] .elfImage
private def dataPages (p : Executable) (base : Loader.Image) : Loader.Image :=
  mapFresh (filePages p base) 0x418000 1 rwPerm []

private theorem map_data (p : Executable) (base : Loader.Image) (size : p.size = 107096)
    (shown : p.mappedByte = p.byte) :
    mapSegment p base (dataSegment.shift 0) = dataPages p base := by
  have present : filePresent p (dataSegment.shift 0) = 0x1318 := by
    unfold filePresent
    rw [size]
    decide
  unfold mapSegment mapBss
  rw [mapFile_eq, ite_eq_left (by decide), ite_eq_left (by decide)]
  unfold LinuxUserProofs.VM.fileBytes
  rw [present, shown]
  rfl

private theorem mapped {p : Executable} (read : readExecutable Img.elfBytes = .ok p)
    (input : Input) (launch : Loader.Launch) (choice : Choice) :
    ∃ base, (Loader.image p input launch choice none).space.pages = (dataPages p base).space.pages ∧
      (Loader.image p input launch choice none).space.regions = (dataPages p base).space.regions ∧
      (Loader.image p input launch choice none).backing = (dataPages p base).backing := by
  obtain ⟨ty, size, earlier, eq⟩ := program_data read
  have bias : Loader.bias p choice = 0 := bias_eq_zero (by rw [ty]; decide) choice
  refine ⟨earlier.foldl (fun s seg => mapSegment p s (seg.shift 0)) (stackImage p input launch choice), ?_⟩
  rw [image_eq_stack, eq, List.foldl_append, List.foldl_cons, List.foldl_nil, bias,
    map_data _ _ size (mappedByte_of_readExecutable read)]
  exact ⟨rfl, rfl, rfl⟩

private def fileRegion : AddressSpace.Region := { pageCount := 2, permissions := rwPerm, kind := .elfImage }
private def backingPage (base : Loader.Image) (a : Nat) :=
  base.backing.nextPage + (a / 4096 - 0x416)

private theorem fileMapping (p : Executable) (base : Loader.Image) {a : Nat}
    (lo : 0x416000 ≤ a) (hi : a < 0x418000) :
    (dataPages p base).space.mappingAt? a =
      some (fileRegion.mapping (a / 4096 - 0x416) { backing := some (backingPage base a) }) := by
  have owns : Owns (filePages p base).space 0x416 fileRegion := by
    unfold filePages
    rw [mapFresh_space]
    exact owns_mapRegion_new _ _ _ _ (by decide)
  unfold dataPages
  rw [mappingAt_mapFresh_apart _ _ _ owns a (by change 0x416 ≤ a / 4096; omega)
      (by change a / 4096 < 0x416 + 2; omega) _ _ _ _ _ _ (Or.inr (by decide))]
  exact mappingAt_mapFresh _ _ _ _ _ _ _ _ (by decide) lo hi

private theorem mappings (p : Executable) (base : Loader.Image) {a : Nat}
    (lo : 0x416000 ≤ a) (hi : a < 0x419000) :
    ∃ m, (dataPages p base).space.mappingAt? a = some m ∧
      m.pagePermissions.read = true ∧ m.pagePermissions.write = true := by
  by_cases file : a < 0x418000
  · exact ⟨_, fileMapping p base lo file, rfl, rfl⟩
  · unfold dataPages
    refine ⟨_, mappingAt_mapFresh _ _ _ _ _ _ _ _ (by decide) (by omega) hi, rfl, rfl⟩

private theorem read_padding (img : Loader.Image) (start pages : Nat) (data : List UInt8)
    (j off : Nat) (small : off < BackingStore.pageSize) (inside : j < pages)
    (past : data.length ≤ j * BackingStore.pageSize + off) :
    (mapFresh img start pages rwPerm [(0, data)] .elfImage).backing.read
      (img.backing.nextPage + j) off = 0 := by
  change (writeRegion (({ img.backing with nextPage := img.backing.nextPage + pages } :
      BackingStore).clearPages img.backing.nextPage pages) img.backing.nextPage 0 data).read _ _ = _
  rw [read_writeRegion _ _ _ _ _ _ small, ite_eq_right (by
    simp only [Nat.add_mul, Nat.add_zero]
    omega)]
  exact read_clearPages_inside _ _ _ _ _ small (by omega)

private theorem read_backing (p : Executable) (base : Loader.Image) {a : Nat}
    (lo : 0x416000 ≤ a) (hi : a < 0x418000) :
    (dataPages p base).backing.read (backingPage base a) (a % 4096) =
      if a < 0x417318 then p.byte (a - 0x401000) else 0 := by
  let j := a / 4096 - 0x416
  let off := a % 4096
  have small : off < 4096 := Nat.mod_lt _ (by decide)
  have first : j < 2 := by dsimp [j]; omega
  have offset : j * 4096 + off = a - 0x416000 := by dsimp [j, off]; omega
  change (dataPages p base).backing.read (base.backing.nextPage + j) off = _
  unfold dataPages
  rw [read_mapFresh_below _ _ _ _ _ _ _ _ _ small (by unfold filePages; rw [mapFresh_nextPage]; omega)]
  unfold filePages
  split
  next inFile =>
    have inside : j * 4096 + off < 0x1318 := by omega
    rw [read_mapFresh_run _ _ _ _ _ _ _ _ _ small (by simpa [bytes, BackingStore.pageSize] using inside)]
    simp only [bytes, List.getD_eq_getElem?_getD, List.getElem?_map, BackingStore.pageSize,
      List.getElem?_range inside, Option.map_some, Option.getD_some]
    exact congrArg p.byte (show 0x15000 + (j * 4096 + off) = a - 0x401000 by omega)
  next pad =>
    exact read_padding base _ _ (bytes p) j off small first
      (by simp only [bytes, List.length_map, List.length_range, BackingStore.pageSize]; omega)

private theorem code_bound {x : BitVec 64 × UInt8} (hx : x ∈ Img.code) : x.1.toNat < 0x416000 := by
  obtain ⟨sec, hsec, hx⟩ := Prelude.ImageSections.mem_toCodeMap.mp hx
  simp only [Img.sections, List.mem_singleton] at hsec
  subst hsec
  have size : Img.load1Section.bytes.size = 0x11056 := by decide +kernel
  have bounds := Prelude.ImageSection.contains_of_mem_toCodeMap (by rw [size]; decide) hx
  rw [size] at bounds
  change _ ∧ x.1.toNat < 0x401000 + 0x11056 at bounds
  omega

/-- The initialized data bytes followed by the loader's zero padding. -/
noncomputable def initialByte (a : Nat) : UInt8 :=
  if a < 0x417318 then UInt8.ofNat (Elf.ByteSource.readLE Img.elfBytes (a - 0x401000) 1) else 0

structure DataAtLaunch (k : KernelData) : Prop where
  access : ∀ (a : BitVec 64) (n : Nat), 0x416000 ≤ a.toNat → a.toNat + n ≤ 0x419000 →
    Readable k a n ∧ Writable Img.code k a n
  byte : ∀ a : BitVec 64, 0x416000 ≤ a.toNat → a.toNat < 0x418000 → memByte k a = initialByte a.toNat

theorem dataAtLaunch {s : KernelState} {tid : Tid} {input : Input} {launch : Loader.Launch}
    (h : LoadedWith Spec.P Img.elfBytes input launch s tid) : DataAtLaunch s.external := by
  obtain ⟨p, choice, read, _, loaded⟩ := h
  obtain ⟨_, size, _⟩ := program_data read
  -- The file has no `PT_INTERP` (`Img.entryOf`), so the loader opens no interpreter.
  have static : p.interpreterHeader = none := by
    have entry := Img.entryOf
    simp only [EntryOf, read, Bool.and_eq_true] at entry
    exact Option.isNone_iff_eq_none.mp entry.1.2
  rw [load_ok_eq_build loaded static]
  let k := (Loader.build Spec.P p input launch choice tid none).external
  have space : Memory.space k = (Loader.image p input launch choice none).space := by
    simp only [k, Memory.space, Linux.build_currentSpace, Option.getD_some]
  obtain ⟨base, pages, regions, backing⟩ := mapped read input launch choice
  have mapping (a : Nat) : (Memory.space k).mappingAt? a = (dataPages p base).space.mappingAt? a :=
    space ▸ Linux.mappingAt?_congr pages regions a
  have inj : AllInjective k := by
    intro x y _ _ different cell hx hy
    rw [space] at hx hy
    exact different (Linux.image_location_injective p input launch choice hx hy)
  constructor
  · intro a n lo hi
    have upper : a.toNat + n ≤ Memory.userLimit := by unfold Memory.userLimit; omega
    have access (i : Nat) (inside : i < n) := mappings p base (a := a.toNat + i) (by omega) (by omega)
    refine ⟨⟨upper, ?_⟩, upper, ?_, ?_⟩
    · intro i inside
      obtain ⟨m, found, r, _⟩ := access i inside
      exact ⟨m, (mapping _).trans found, by simp [Machine.Platform.access, AddressSpace.Permissions.allows, r]⟩
    · intro i inside
      obtain ⟨m, found, _, w⟩ := access i inside
      exact ⟨m, (mapping _).trans found, w⟩
    · intro x hx
      have below := code_bound hx
      exact inj.apart (by unfold Memory.userLimit; omega) upper (Or.inl (by change x.1.toNat + 1 ≤ a.toNat; omega))
  · intro a lo hi
    rw [memByte_kernel _ _ (by unfold Memory.userLimit; omega)]
    have addr := (mapping _).trans (fileMapping p base lo hi)
    rw [Memory.byte, Memory.location_of_mapping _ _ _ (backingPage base a.toNat) addr rfl]
    change (Loader.image p input launch choice none).backing.read _ _ = _
    rw [backing, BackingStore.pageSize, read_backing p base lo hi]
    unfold initialByte
    split
    · exact byte_of_readExecutable read _ (by omega)
    · rfl

noncomputable def initialLoad (a bits : Nat) : BitVec bits :=
  (List.range (bits / 8)).foldl (fun acc i =>
    acc ||| (BitVec.ofNat bits (initialByte (a + i)).toNat <<< (8 * i))) 0

theorem DataAtLaunch.load {k : KernelData} (h : DataAtLaunch k) (a : BitVec 64) (bits : Nat)
    (lo : 0x416000 ≤ a.toNat) (hi : a.toNat + bits / 8 ≤ 0x418000) :
    memLoad k a bits = initialLoad a.toNat bits := by
  have step (i : Nat) (inside : i < bits / 8) :
      memByte k (a + BitVec.ofNat 64 i) = initialByte (a.toNat + i) := by
    have eq := toNat_add_ofNat (a := a) (n := bits / 8) (by unfold Memory.userLimit; omega) inside
    rw [h.byte _ (eq ▸ (by omega)) (eq ▸ (by omega)), eq]
  unfold memLoad initialLoad
  generalize hs : List.range (bits / 8) = xs
  have dom (i : Nat) (mem : i ∈ xs) : i < bits / 8 := List.mem_range.mp (hs ▸ mem)
  clear hs
  generalize (0 : BitVec bits) = acc
  induction xs generalizing acc with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons, step i (dom i (.head _))]
    exact ih (fun j hj => dom j (.tail _ hj)) _

end ProvableZdr.Llama2c.Musl.Stdio.LaunchImage
