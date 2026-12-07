import ProvableZdr.Llama2c.Basic.Space.Regions
import ProvableZdr.Basic
import LinuxUserProofs.Lift.Eval
import LinuxUserProofs.Musl.InitTls.MappedSuccess
import LinuxUserPrelude.Observable.Change
import LinuxUserProofs.Memory.Regions
import LinuxUserProofs.Step.Execution

/-! Frames for the address-space operations used by runq. All ranges in the
mapping lemmas are measured in pages. Instruction contracts use byte addresses. -/

namespace ProvableZdr.Llama2c.Basic.Space

open LinuxUser LinuxUserProofs X86Proofs X86Proofs.Lift X86.UserProcess
open LinuxUserProofs.Memory.Regions

/-- Every byte of a range belongs to a tracked set. -/
def Covers (S : Nat → Prop) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, S (a.toNat + i)

/-- The byte at this address is outside the changed virtual page interval. -/
def Outside (start count address : Nat) : Prop :=
  address / BackingStore.pageSize < start ∨ start + count ≤ address / BackingStore.pageSize

/-- Both the tmpfs pages and all pages in the current mappings have been allocated. -/
structure Allocated (k : KernelData) : Prop where
  files : ∀ p ∈ k.fileSystem.pages, p < k.backing.nextPage
  mapped : ∀ x p off, Memory.location (Memory.space k) x = some (p, off) → p < k.backing.nextPage

/-- A writable mapping cannot expose a tmpfs backing page. The checkpoint's read-only
mapping may expose one. -/
def FilesApart (k : KernelData) : Prop :=
  ∀ x m p, (Memory.space k).mappingAt? x = some m → m.permissions.write = true →
    m.backing = some p → p ∉ k.fileSystem.pages

/-- Changes to page tables and to the backing allocator, as seen by instruction contracts. -/
structure Frame (k k' : KernelData) (S : Nat → Prop) : Prop where
  mappings : ∀ x, S x → (Memory.space k').mappingAt? x = (Memory.space k).mappingAt? x
  backing : ∀ p, p < k.backing.nextPage → ∀ off, off < BackingStore.pageSize →
    k'.backing.read p off = k.backing.read p off
  tree : k'.fileSystem = k.fileSystem

theorem Frame.location {k k' S} (frame : Frame k k' S) {x : Nat} (hx : S x) :
    Memory.location (Memory.space k') x = Memory.location (Memory.space k) x := by
  simp only [Memory.location, AddressSpace.resolve, frame.mappings x hx]

theorem Frame.injective {k k' S} (frame : Frame k k' S) (inj : Injective k S) : Injective k' S := by
  intro x y hx hy hxy cell
  rw [frame.location hx, frame.location hy]
  exact inj x y hx hy hxy cell

private theorem offset_eq {a : BitVec 64} {i n : Nat} (low : a.toNat + n ≤ Memory.userLimit)
    (hi : i < n) : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  unfold Memory.userLimit at low
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem Frame.apart {k k' S} (frame : Frame k k' S) {a b : BitVec 64} {n m : Nat}
    (la : a.toNat + n ≤ Memory.userLimit) (lb : b.toNat + m ≤ Memory.userLimit)
    (ha : Covers S a n) (hb : Covers S b m) (h : Apart k a n b m) : Apart k' a n b m := by
  intro i hi j hj cell
  have left := frame.location (ha i hi)
  have right := frame.location (hb j hj)
  rw [← offset_eq la hi] at left
  rw [← offset_eq lb hj] at right
  rw [left, right]
  exact h i hi j hj cell

theorem Frame.accessible {k k' S} (frame : Frame k k' S) {access a n}
    (covered : Covers S a n) (h : Accessible access k a n) : Accessible access k' a n := by
  intro i hi
  rw [frame.mappings _ (covered i hi)]
  exact h i hi

theorem Frame.readable {k k' S} (frame : Frame k k' S) {a n}
    (covered : Covers S a n) (h : Readable k a n) : Readable k' a n :=
  ⟨h.1, frame.accessible covered h.2⟩

theorem Frame.writable {k k' S} (frame : Frame k k' S) {code a n}
    (text : ∀ x ∈ code, x.1.toNat + 1 ≤ Memory.userLimit ∧ Covers S x.1 1)
    (covered : Covers S a n) (h : Writable code k a n) : Writable code k' a n :=
  ⟨h.1, frame.accessible covered h.2.1, fun x hx =>
    frame.apart (text x hx).1 h.1 (text x hx).2 covered (h.2.2 x hx)⟩

theorem Frame.load {k k' S} (frame : Frame k k' S) (alloc : Allocated k) {a n}
    (low : a.toNat + n / 8 ≤ Memory.userLimit) (covered : Covers S a (n / 8)) :
    memLoad k' a n = memLoad k a n := by
  apply memLoad_congr
  intro i hi
  have atByte := offset_eq low hi
  have lim : (a + BitVec.ofNat 64 i).toNat < Memory.userLimit := by omega
  rw [memByte_kernel _ _ lim, memByte_kernel _ _ lim, atByte]
  unfold Memory.byte
  rw [frame.location (covered i hi)]
  cases loc : Memory.location (Memory.space k) (a.toNat + i) with
  | none => rfl
  | some cell =>
    exact frame.backing cell.1 (alloc.mapped _ _ _ loc) _ (LinuxUserProofs.Memory.location_offset _ _ _ _ loc)

theorem Frame.files {s s' : KernelState} {S} (frame : Frame s.external s'.external S)
    (alloc : Allocated s.external) : LinuxUserPrelude.FileSystemUnchanged s s' :=
  ⟨frame.tree, fun p hp => frame.backing p (alloc.files p hp)⟩

private theorem space_eq {k : KernelData} {t : Task} {sp : AddressSpace}
    (cur : k.currentTask? = some t) (found : k.space? t.space = some sp) : Memory.space k = sp := by
  simp [Memory.space, KernelData.currentSpace?, cur, found]

private theorem modify_eq {k : KernelData} {t : Task} {sp : AddressSpace}
    (cur : k.currentTask? = some t) (found : k.space? t.space = some sp)
    (f : AddressSpace → AddressSpace) : Memory.space (k.modifySpace t.space f) = f sp := by
  have cmp (a b : AddressSpaceId) : compare a b = compare a.val b.val := by
    cases a; cases b; simp [compare, instOrdAddressSpaceId.ord]
  letI : Std.TransCmp (compare : AddressSpaceId → AddressSpaceId → Ordering) := {
    eq_swap := by intro a b; rw [cmp, cmp]; exact Std.OrientedCmp.eq_swap
    isLE_trans := by intro a b c; rw [cmp, cmp, cmp]; exact Std.TransCmp.isLE_trans }
  apply space_eq (t := t) (show (k.modifySpace t.space f).currentTask? = some t from cur)
  change (k.spaces.modify t.space f)[t.space]? = some (f sp)
  rw [Std.TreeMap.getElem?_modify_self, show k.spaces[t.space]? = some sp from found]
  rfl

/-- **The regions of an address space are positive and in order without overlap**: what
`AddressSpace.valid` gives (`valid_regions`), and all the address-space lemmas use. Unlike
`valid` (which also counts pages), the heap's `mmap`, `mprotect` and `brk` keep it directly
(upstream's `mapRegion_regions_ordered`, `protectOrdered`). -/
def RegionsOk (sp : AddressSpace) : Prop :=
  (∀ entry ∈ sp.regions.toList, 0 < entry.2.pageCount) ∧
    sp.regions.toList.Pairwise (fun left right => left.1 + left.2.pageCount ≤ right.1)

theorem RegionsOk.of_valid {sp : AddressSpace} (h : sp.valid = true) : RegionsOk sp :=
  valid_regions sp h

section Updates

variable {k : KernelData} {t : Task} {sp : AddressSpace}
    (cur : k.currentTask? = some t) (found : k.space? t.space = some sp) (valid : RegionsOk sp)

include cur found valid

theorem fresh (start count : Nat) (perm : AddressSpace.Permissions) :
    Frame k (k.mapFreshPages t.space start count perm) (Outside start count) := by
  obtain ⟨pos, ord⟩ := valid
  obtain ⟨current, backing, _, _⟩ := Musl.InitTls.mapFresh_current cur found start count perm
  refine ⟨?_, ?_, rfl⟩
  · intro x outside
    rw [space_eq cur found, Memory.space, current, Option.getD_some, mappingAt?_eq_mappings,
      mapPages_mapping _ _ _ _ _ _ _ pos ord, ite_eq_right (by unfold Outside at outside; omega),
      ← mappingAt?_eq_mappings]
  · intro p hp off hoff
    rw [backing, VM.read_clearPages_outside _ _ _ _ _ hoff (fun h => (Nat.not_le_of_gt hp) h.1)]
    rfl

/-- Successful anonymous mapping. MAP_FIXED may replace live pages in the interval. -/
theorem mmapAnon (address len : BitVec 64) (dest : Nat) (prot flags : BitVec 64)
    (shape : flags = 0x22 ∨ flags = 0x32) :
    let a : Syscalls.Memory.Mmap.Arguments := ⟨address, len, prot, flags, -1, 0⟩
    Frame k (Syscalls.Memory.Mmap.install k t.space a dest).kernel
      (Outside (dest / BackingStore.pageSize) (Syscalls.Memory.Range.pageCount len)) := by
  rcases shape with rfl | rfl <;>
    simp only [Syscalls.Memory.Mmap.install, Syscalls.Effect.returning,
      Syscalls.Memory.Mmap.Arguments.permissions, Syscalls.Memory.Mmap.Arguments.hasFlag,
      Syscalls.Memory.Mmap.Arguments.mappingType, Syscalls.Memory.Mmap.Arguments.MAP_TYPE,
      Syscalls.Memory.Mmap.Arguments.MAP_SHARED, Syscalls.Memory.Mmap.Arguments.MAP_GROWSDOWN,
      BitVec.reduceAnd, BitVec.reduceBEq, Bool.false_eq_true,
      ite_false] <;> apply fresh cur found valid

theorem guard (address len : BitVec 64) :
    let a : Syscalls.Memory.Mmap.Arguments := ⟨address, len, 0, 0x32, -1, 0⟩
    Frame k (Syscalls.Memory.Mmap.install k t.space a address.toNat).kernel
      (Outside (address.toNat / BackingStore.pageSize) (Syscalls.Memory.Range.pageCount len)) :=
  mmapAnon cur found valid _ _ _ _ _ (Or.inr rfl)

theorem unmap (start count : Nat) :
    Frame k (k.unmapPages t.space start count) (Outside start count) := by
  obtain ⟨pos, ord⟩ := valid
  refine ⟨?_, fun _ _ _ _ => rfl, rfl⟩
  intro x outside
  unfold Outside at outside
  rw [KernelData.unmapPages, modify_eq cur found, space_eq cur found, mappingAt?_eq_mappings,
    unmapPages_mapping _ _ _ _ pos ord, ite_eq_left outside, ← mappingAt?_eq_mappings]

/-- Writable pages inside the new interval are fresh even when MAP_FIXED replaces
a region. This also covers the PROT_NONE guard. -/
theorem fresh_filesApart (start count : Nat) (perm : AddressSpace.Permissions)
    (alloc : Allocated k) (apart : FilesApart k) :
    FilesApart (k.mapFreshPages t.space start count perm) := by
  intro x m p mapped writable backed inFile
  obtain ⟨pos, ord⟩ := valid
  obtain ⟨current, _, _, _⟩ := Musl.InitTls.mapFresh_current cur found start count perm
  rw [Memory.space, current, Option.getD_some, mappingAt?_eq_mappings,
    mapPages_mapping _ _ _ _ _ _ _ pos ord] at mapped
  change p ∈ k.fileSystem.pages at inFile
  split at mapped
  · cases mapped
    change some (k.backing.nextPage + _) = some p at backed
    exact (Nat.not_le_of_gt (alloc.files p inFile)) ((Option.some.inj backed) ▸ Nat.le_add_right _ _)
  · apply apart x m p _ writable backed inFile
    rwa [space_eq cur found, mappingAt?_eq_mappings]

theorem unmap_filesApart (start count : Nat) (apart : FilesApart k) :
    FilesApart (k.unmapPages t.space start count) := by
  intro x m p mapped writable backed inFile
  obtain ⟨pos, ord⟩ := valid
  rw [KernelData.unmapPages, modify_eq cur found, mappingAt?_eq_mappings,
    unmapPages_mapping _ _ _ _ pos ord] at mapped
  split at mapped
  · apply apart x m p _ writable backed inFile
    rwa [space_eq cur found, mappingAt?_eq_mappings]
  · contradiction

omit valid in
/-- The final brk update changes only the break, after any map or unmap.
This includes moving the break within its current page. -/
theorem brkSet (br : AddressSpace.ProgramBreak) (S : Nat → Prop) :
    Frame k (k.modifySpace t.space fun s => { s with programBreak := br }) S := by
  refine ⟨?_, fun _ _ _ _ => rfl, rfl⟩
  intro x _
  rw [modify_eq cur found, space_eq cur found]
  rfl

end Updates

theorem Frame.trans {a b c S} (first : Frame a b S) (second : Frame b c S)
    (grows : a.backing.nextPage ≤ b.backing.nextPage) : Frame a c S :=
  ⟨fun x hx => (second.mappings x hx).trans (first.mappings x hx),
   fun p hp o ho => (second.backing p (Nat.lt_of_lt_of_le hp grows) o ho).trans
     (first.backing p hp o ho), second.tree.trans first.tree⟩

/-- The launch spec supplies a dense page map. Without this premise syncFile
can allocate a backing page for a hole and update the file-system tree. -/
private theorem dense_fill {k : KernelData} {file size pages}
    (known : k.fileSystem.contents.get? file = some (.known size pages))
    (dense : ∀ i < BackingStore.pageCount size, (pages.get? i).isSome = true) (xs : List Nat) :
    k.fillHoles file xs = k := by
  have foldSame (f : KernelData → Nat → KernelData) (step : ∀ i, f k i = k) :
      ∀ l : List Nat, l.foldl f k = k := by
    intro l
    induction l with
    | nil => rfl
    | cons i xs ih => rwa [List.foldl_cons, step]
  apply foldSame
  intro i
  simp only [known]
  by_cases hi : BackingStore.pageCount size ≤ i
  · simp [hi]
  · rw [dense i (by omega)]
    simp only [Bool.or_true, ↓reduceIte]

private theorem pageMap_same (sp : AddressSpace) (q : Nat)
    (modify : Nat → AddressSpace.Page → AddressSpace.Page)
    (same : ∀ d, modify q d = d) :
    ({sp with pages := sp.pages.map modify} : AddressSpace).mapping? q = sp.mapping? q := by
  unfold AddressSpace.mapping?
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
  cases old : sp.pages[q]? <;> simp only [Option.map_none, Option.map_some, same] <;> rfl

private theorem sync_dense {k : KernelData} {file size pages}
    (known : k.fileSystem.contents.get? file = some (.known size pages))
    (dense : ∀ i < BackingStore.pageCount size, (pages.get? i).isSome = true)
    {t : Task} {sp : AddressSpace} (cur : k.currentTask? = some t)
    (found : k.space? t.space = some sp) :
    let synced := k.syncFile file
    synced.fileSystem = k.fileSystem ∧ synced.backing = k.backing ∧
    ∀ q, (∀ m page, sp.mapping? q = some m → m.kind.filePage? = some page → page.file ≠ file) →
      (Memory.space synced).mapping? q = sp.mapping? q := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact ⟨rfl, rfl, fun _ _ => by rw [space_eq cur found]⟩
  · rw [dense_fill known dense, known]
    refine ⟨rfl, rfl, ?_⟩
    intro q away
    rw [space_eq (t := t) (by exact cur) (by
      change (k.spaces.map _)[t.space]? = some _
      rw [Std.TreeMap.getElem?_map, show k.spaces[t.space]? = some sp from found]
      rfl)]
    apply pageMap_same
    intro d
    cases mh : sp.mapping? q with
    | none => rfl
    | some m =>
      cases kind : m.kind with
      | privateFile pg =>
        have h := away m pg mh (by rw [kind]; rfl)
        simp [kind, h]
      | sharedFile pg w =>
        have h := away m pg mh (by rw [kind]; rfl)
        simp [kind, h]
      | _ => simp [kind]

private theorem pageMap_permissions (sp : AddressSpace) (q : Nat)
    (f : Nat → AddressSpace.Page → AddressSpace.Page) :
    (({sp with pages := sp.pages.map f} : AddressSpace).mapping? q).map (·.permissions) =
      (sp.mapping? q).map (·.permissions) := by
  unfold AddressSpace.mapping?
  rw [show ({sp with pages := sp.pages.map f} : AddressSpace).region? q = sp.region? q from rfl]
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
  cases data : sp.pages[q]? <;> cases region : sp.region? q <;> rfl

private theorem sync_dense_permissions {k : KernelData} {file size pages}
    (known : k.fileSystem.contents.get? file = some (.known size pages))
    (dense : ∀ i < BackingStore.pageCount size, (pages.get? i).isSome = true)
    {t : Task} {sp : AddressSpace} (cur : k.currentTask? = some t)
    (found : k.space? t.space = some sp) (q : Nat) :
    ((Memory.space (k.syncFile file)).mapping? q).map (·.permissions) =
      (sp.mapping? q).map (·.permissions) := by
  unfold KernelData.syncFile
  dsimp only
  split
  · rw [space_eq cur found]
  · rw [dense_fill known dense, known]
    rw [space_eq (t := t) (by exact cur) (by
      change (k.spaces.map _)[t.space]? = some _
      rw [Std.TreeMap.getElem?_map, show k.spaces[t.space]? = some sp from found]
      rfl)]
    exact pageMap_permissions sp q _

private theorem mapping_data {s : AddressSpace} {q : Nat} {m : AddressSpace.Mapping}
    (h : s.mapping? q = some m) :
    ∃ d, s.pages[q]? = some d ∧ d.backing = m.backing ∧ d.fileState = m.fileState := by
  unfold AddressSpace.mapping? at h
  simp only [Std.TreeMap.get?_eq_getElem?] at h
  cases d : s.pages[q]? <;> rw [d] at h
  · contradiction
  cases r : s.region? q <;> rw [r] at h
  · contradiction
  cases h
  exact ⟨_, rfl, rfl, rfl⟩

private theorem sync_new_backing {k : KernelData} {file size pages}
    (known : k.fileSystem.contents.get? file = some (.known size pages))
    (dense : ∀ i < BackingStore.pageCount size, (pages.get? i).isSome = true)
    {t : Task} {sp : AddressSpace} (cur : k.currentTask? = some t)
    (found : k.space? t.space = some sp) {q idx p : Nat} {old after : AddressSpace.Mapping}
    (mapped : sp.mapping? q = some old) (kind : old.kind = .privateFile ⟨file,idx⟩)
    (empty : old.backing = none) (state : old.fileState = .file)
    (result : (Memory.space (k.syncFile file)).mapping? q = some after)
    (back : after.backing = some p) : pages.get? idx = some p := by
  unfold KernelData.syncFile at result
  dsimp only at result
  split at result
  · rw [space_eq cur found, mapped] at result
    cases result; rw [empty] at back; contradiction
  · rw [dense_fill known dense, known] at result
    rw [space_eq (t := t) (by exact cur) (by
      change (k.spaces.map _)[t.space]? = some _
      rw [Std.TreeMap.getElem?_map, show k.spaces[t.space]? = some sp from found]
      rfl)] at result
    obtain ⟨d, hd, _, st⟩ := mapping_data mapped
    obtain ⟨d', hd', db, _⟩ := mapping_data result
    change (sp.pages.map _)[q]? = some d' at hd'
    rw [Std.TreeMap.getElem?_map, hd, Option.map_some] at hd'
    simp only [mapped, Option.map_some, kind, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, st, state] at hd'
    by_cases endFile : BackingStore.pageCount size ≤ idx
    · simp only [endFile, ↓reduceIte] at hd'
      cases hd'; have impossible : (none : Option Nat) = some p := db.trans back; contradiction
    · simp only [endFile, ↓reduceIte] at hd'
      cases hd'; exact db.trans back

/-- The first private, read-only checkpoint mapping from offset zero. There is
no prior mapping of this file in the preserved range. The release flags
request zero populated private copies. An untouched tokenizer/heap/stack/code
byte can retain its mapping even though syncFile visits every address space. -/
theorem mmapFileRO_frame_and_permissions {k : KernelData} {t : Task} {sp : AddressSpace} {file size pages}
    (cur : k.currentTask? = some t) (found : k.space? t.space = some sp) (valid : RegionsOk sp)
    (known : k.fileSystem.contents.get? file = some (.known size pages))
    (dense : ∀ i < BackingStore.pageCount size, (pages.get? i).isSome = true)
    (dest : Nat) (len fd : BitVec 64)
    (old : ∀ x, Outside (dest / BackingStore.pageSize) (Syscalls.Memory.Range.pageCount len) x →
      ∀ m pg, sp.mappingAt? x = some m → m.kind.filePage? = some pg → pg.file ≠ file) :
    let a : Syscalls.Memory.Mmap.Arguments := ⟨0, len, 1, 2, fd, 0⟩
    Frame k (Syscalls.Memory.Mmap.installFile k t.space a file dest false ⟨0, Nat.zero_le _⟩).kernel
      (Outside (dest / BackingStore.pageSize) (Syscalls.Memory.Range.pageCount len)) ∧
    ∀ x, ¬Outside (dest / BackingStore.pageSize) (Syscalls.Memory.Range.pageCount len) x →
      ((Memory.space (Syscalls.Memory.Mmap.installFile k t.space a file dest false ⟨0, Nat.zero_le _⟩).kernel).mappingAt? x).map
        (·.permissions) = some a.permissions ∧
      ∀ m p, (Memory.space (Syscalls.Memory.Mmap.installFile k t.space a file dest false ⟨0, Nat.zero_le _⟩).kernel).mappingAt? x = some m →
        m.backing = some p → pages.get? (x / BackingStore.pageSize - dest / BackingStore.pageSize) = some p := by
  let a : Syscalls.Memory.Mmap.Arguments := ⟨0, len, 1, 2, fd, 0⟩
  let first := dest / BackingStore.pageSize
  let r : AddressSpace.Region := {
    pageCount := Syscalls.Memory.Range.pageCount len
    permissions := a.permissions
    kind := Syscalls.Memory.Mmap.fileKind a false ⟨file, 0⟩ }
  let add := fun (s : AddressSpace) => s.mapRegion first r fun _ => {backing := none}
  let installed := k.modifySpace t.space add
  have selected : installed.space? t.space = some (add sp) := by
    change (k.spaces.modify t.space add)[t.space]? = some _
    rw [Std.TreeMap.getElem?_modify_self, show k.spaces[t.space]? = some sp from found]
    rfl
  have h := sync_dense (k := installed) (file := file) (size := size) (pages := pages)
    known dense (t := t) (by exact cur) selected
  dsimp only [Syscalls.Memory.Mmap.installFile, Syscalls.Effect.returning,
    Syscalls.Memory.Mmap.mapFilePages, Nat.zero_mul, KernelData.copyFilePages, ↓reduceIte]
  simp only [Nat.zero_mul, ↓reduceIte]
  change Frame k (installed.syncFile file) (Outside first r.pageCount) ∧
    ∀ x, ¬Outside first r.pageCount x →
      ((Memory.space (installed.syncFile file)).mappingAt? x).map (·.permissions) = some a.permissions ∧
      ∀ m p, (Memory.space (installed.syncFile file)).mappingAt? x = some m →
        m.backing = some p → pages.get? (x / BackingStore.pageSize - first) = some p
  constructor
  · refine ⟨?_, fun _ _ _ _ => by rw [h.2.1]; rfl, h.1⟩
    intro x outside
    have same : (add sp).mappingAt? x = sp.mappingAt? x := by
      rcases valid with ⟨pos, ord⟩
      rw [mappingAt?_eq_mappings, mapRegion_mapping _ _ _ _ _ pos ord, ite_eq_right ?_,
        ← mappingAt?_eq_mappings]
      change ¬(dest / BackingStore.pageSize ≤ x / BackingStore.pageSize ∧
        x / BackingStore.pageSize < dest / BackingStore.pageSize + Syscalls.Memory.Range.pageCount len)
      change Outside (dest / BackingStore.pageSize) (Syscalls.Memory.Range.pageCount len) x at outside
      unfold Outside at outside
      omega
    rw [space_eq cur found]
    exact (h.2.2 _ (fun m pg hm hp => old x outside m pg (same ▸ hm) hp)).trans same
  · intro x inside
    let q := x / BackingStore.pageSize
    let page := r.mapping (q - first) {backing := none}
    have placed : (add sp).mapping? q = some page := by
      rw [← get?_mappings, mapRegion_mapping _ _ _ _ _ (valid).1
        (valid).2, ite_eq_left ?_]
      unfold Outside at inside
      change first ≤ q ∧ q < first + r.pageCount
      dsimp only [q]; omega
    constructor
    · exact (sync_dense_permissions (k := installed) known dense (by exact cur) selected q).trans
        (by rw [placed]; rfl)
    · intro m p hm hb
      apply sync_new_backing (k := installed) known dense (by exact cur) selected placed _ rfl rfl hm hb
      simp [page, AddressSpace.Region.mapping, r, Syscalls.Memory.Mmap.fileKind,
        Syscalls.Memory.Mmap.sharesFile, Syscalls.Memory.Mmap.Arguments.mappingType,
        Syscalls.Memory.Mmap.Arguments.MAP_TYPE, Syscalls.Memory.Mmap.Arguments.MAP_SHARED,
        Syscalls.Memory.Mmap.Arguments.MAP_SHARED_VALIDATE, a, AddressSpace.BackingKind.advance, q]

theorem mmapFileRO {k : KernelData} {t : Task} {sp : AddressSpace} {file size pages}
    (cur : k.currentTask? = some t) (found : k.space? t.space = some sp) (valid : RegionsOk sp)
    (known : k.fileSystem.contents.get? file = some (.known size pages))
    (dense : ∀ i < BackingStore.pageCount size, (pages.get? i).isSome = true)
    (dest : Nat) (len fd : BitVec 64)
    (old : ∀ x, Outside (dest / BackingStore.pageSize) (Syscalls.Memory.Range.pageCount len) x →
      ∀ m pg, sp.mappingAt? x = some m → m.kind.filePage? = some pg → pg.file ≠ file) :
    let a : Syscalls.Memory.Mmap.Arguments := ⟨0, len, 1, 2, fd, 0⟩
    Frame k (Syscalls.Memory.Mmap.installFile k t.space a file dest false ⟨0, Nat.zero_le _⟩).kernel
      (Outside (dest / BackingStore.pageSize) (Syscalls.Memory.Range.pageCount len)) :=
  (mmapFileRO_frame_and_permissions cur found valid known dense dest len fd old).1

theorem mmapFileRO_filesApart {k : KernelData} {t : Task} {sp : AddressSpace} {file size pages}
    (cur : k.currentTask? = some t) (found : k.space? t.space = some sp) (valid : RegionsOk sp)
    (known : k.fileSystem.contents.get? file = some (.known size pages))
    (dense : ∀ i < BackingStore.pageCount size, (pages.get? i).isSome = true)
    (dest : Nat) (len fd : BitVec 64)
    (old : ∀ x, Outside (dest / BackingStore.pageSize) (Syscalls.Memory.Range.pageCount len) x →
      ∀ m pg, sp.mappingAt? x = some m → m.kind.filePage? = some pg → pg.file ≠ file) (apart : FilesApart k) :
    let a : Syscalls.Memory.Mmap.Arguments := ⟨0, len, 1, 2, fd, 0⟩
    FilesApart (Syscalls.Memory.Mmap.installFile k t.space a file dest false ⟨0, Nat.zero_le _⟩).kernel := by
  have h := mmapFileRO_frame_and_permissions cur found valid known dense dest len fd old
  dsimp only
  intro x m p hm hw hb
  rw [h.1.tree]
  by_cases out : Outside (dest / BackingStore.pageSize) (Syscalls.Memory.Range.pageCount len) x
  · exact apart x m p ((h.1.mappings x out).symm.trans hm) hw hb
  · have hp := (h.2 x out).1
    rw [hm, Option.map_some] at hp
    rw [Option.some.inj hp] at hw
    simp [Syscalls.Memory.Mmap.Arguments.permissions, Syscalls.Memory.protectionPermissions,
      Syscalls.Memory.PROT_WRITE] at hw

private theorem mapping_of_location {sp : AddressSpace} {x p off : Nat}
    (h : Memory.location sp x = some (p,off)) :
    ∃ m, sp.mappingAt? x = some m ∧ m.backing = some p := by
  unfold Memory.location AddressSpace.resolve at h
  cases m : sp.mappingAt? x with
  | none => rw [m] at h; contradiction
  | some value =>
    rw [m] at h
    cases b : value.backing with
    | none => simp [b] at h
    | some v =>
      simp only [Option.bind_some, b, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨_, rfl, h.1 ▸ b⟩

/-- Enlarging an injective tracked set to include the read-only checkpoint.
The caller supplies the file-page uniqueness and separation facts for the
launch; dense contents alone can contain aliases. -/
theorem mmapFileRO_injective {k : KernelData} {t : Task} {sp : AddressSpace} {file size pages}
    (cur : k.currentTask? = some t) (found : k.space? t.space = some sp) (valid : RegionsOk sp)
    (known : k.fileSystem.contents.get? file = some (.known size pages))
    (dense : ∀ i < BackingStore.pageCount size, (pages.get? i).isSome = true)
    (dest : Nat) (len fd : BitVec 64)
    (old : ∀ x, Outside (dest / BackingStore.pageSize) (Syscalls.Memory.Range.pageCount len) x →
      ∀ m pg, sp.mappingAt? x = some m → m.kind.filePage? = some pg → pg.file ≠ file)
    (S : Nat → Prop) (inj : Injective k S)
    (unique : ∀ i j p, pages.get? i = some p → pages.get? j = some p → i = j)
    (separate : ∀ x, S x → Outside (dest / BackingStore.pageSize) (Syscalls.Memory.Range.pageCount len) x →
      ∀ i p off, pages.get? i = some p → Memory.location sp x ≠ some (p, off)) :
    let a : Syscalls.Memory.Mmap.Arguments := ⟨0, len, 1, 2, fd, 0⟩
    Injective (Syscalls.Memory.Mmap.installFile k t.space a file dest false ⟨0, Nat.zero_le _⟩).kernel
      (fun x => S x ∨ ¬Outside (dest / BackingStore.pageSize) (Syscalls.Memory.Range.pageCount len) x) := by
  let first := dest / BackingStore.pageSize
  let count := Syscalls.Memory.Range.pageCount len
  have h := mmapFileRO_frame_and_permissions cur found valid known dense dest len fd old
  dsimp only
  intro x y sx sy ne cell lx ly
  obtain ⟨p,off⟩ := cell
  let args : Syscalls.Memory.Mmap.Arguments := ⟨0,len,1,2,fd,0⟩
  let out := (Syscalls.Memory.Mmap.installFile k t.space args file dest false ⟨0, Nat.zero_le _⟩).kernel
  have inside (x : Nat) (hx : ¬Outside first count x)
      (loc : Memory.location (Memory.space out) x = some (p,off)) :
      pages.get? (x / BackingStore.pageSize - first) = some p := by
    obtain ⟨m, hm, hb⟩ := mapping_of_location loc
    exact (h.2 x hx).2 m p hm hb
  by_cases ox : Outside first count x <;> by_cases oy : Outside first count y
  · exact inj x y (sx.resolve_right (fun n => n ox)) (sy.resolve_right (fun n => n oy)) ne _
      ((h.1.location ox).symm.trans lx) ((h.1.location oy).symm.trans ly)
  · exact separate x (sx.resolve_right (fun n => n ox)) ox _ _ _ (inside y oy ly)
      ((space_eq cur found) ▸ (h.1.location ox).symm.trans lx)
  · exact separate y (sy.resolve_right (fun n => n oy)) oy _ _ _ (inside x ox lx)
      ((space_eq cur found) ▸ (h.1.location oy).symm.trans ly)
  · have same := unique _ _ p (inside x ox lx) (inside y oy ly)
    have offset := (LinuxUserProofs.Memory.location_offset_eq _ _ _ lx).symm.trans
      (LinuxUserProofs.Memory.location_offset_eq _ _ _ ly)
    unfold Outside at ox oy
    have q : x / BackingStore.pageSize = y / BackingStore.pageSize := by omega
    apply ne
    calc
      _ = x % BackingStore.pageSize + BackingStore.pageSize * (x / BackingStore.pageSize) :=
        (Nat.mod_add_div _ _).symm
      _ = _ := by rw [offset, q, Nat.mod_add_div]

theorem Frame.refl (k : KernelData) (S : Nat → Prop) : Frame k k S :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, rfl⟩

theorem Frame.restrict {k k' S T} (frame : Frame k k' S) (sub : ∀ x, T x → S x) :
    Frame k k' T := ⟨fun x hx => frame.mappings x (sub x hx), frame.backing, frame.tree⟩

theorem Frame.filesApart {k k'} (frame : Frame k k' (fun _ => True)) (apart : FilesApart k) :
    FilesApart k' := by
  intro x m p hm hw hb
  rw [frame.tree]
  exact apart x m p ((frame.mappings x trivial) ▸ hm) hw hb

section SyscallUpdates
open Syscalls.Memory
variable {k : KernelData} {t : Task} {sp : AddressSpace}
    (cur : k.currentTask? = some t) (found : k.space? t.space = some sp)
    (valid : RegionsOk sp)

include cur found
theorem splitRange (start count : Nat) (ord : Regions.Ordered sp) :
    Frame k (k.modifySpace t.space (·.splitRange start count)) (fun _ => True) := by
  refine ⟨?_, fun _ _ _ _ => rfl, rfl⟩
  intro x _
  rw [modify_eq cur found, space_eq cur found]
  exact Regions.splitRange sp start count ord _

include valid
omit cur found valid in
/-- A rejected nonfixed MAP_PRIVATE file selection has no kernel effects. -/
theorem mmapFileRO_failure {kernel : KernelData} {spaceId : AddressSpaceId} (s : AddressSpace)
    (a : Mmap.Arguments) (privateFlag : a.flags = 2) (source : Mmap.Source)
    (reply : Mmap.Choice s kernel.placementFloor a
      (.ofFile a source.waits (source.preUnmapRefused s kernel.capMmapFloor a)))
    {failure : Syscalls.Effect} (failed : Mmap.selectFile kernel spaceId s a source reply = .error failure) :
    failure.kernel = kernel := by
  have noReplace : a.replaces = false := by
    simp [Mmap.Arguments.replaces, Mmap.Arguments.hasFlag, Mmap.Arguments.MAP_FIXED, privateFlag]
  cases source with
  | badDescriptor => cases failed; rfl
  | file file metadata opened =>
    cases reply with
    | allocated addr =>
      simp only [Mmap.selectFile, Mmap.Choice.resolve] at failed
      split at failed <;> cases failed; rfl
    | failed e =>
      simp only [Mmap.selectFile, Mmap.Choice.resolve, noReplace, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte] at failed
      cases failed; rfl
    | failedAfterUnmap e replaces => rw [noReplace] at replaces; contradiction

/-- Success uses the chosen address. A failed fixed replacement can retain VMA
splits or remove the replaced range at its hint. -/
def mmapAddress {s : AddressSpace} {m : Nat} {a : Mmap.Arguments} {form : Mmap.Form} : Mmap.Choice s m a form → Nat
  | .allocated address => address.val
  | _ => a.addressHint.toNat

theorem mmapAnon_effect (a : Mmap.Arguments) (reply : Mmap.Choice sp k.placementFloor a (.ofAnonymous a))
    (flags : a.flags = 0x22 ∨ a.flags = 0x32) (alloc : Allocated k) (apart : FilesApart k) :
    Frame k (Mmap.effect k t.space sp a reply).kernel
      (Outside (mmapAddress reply / BackingStore.pageSize) (Range.pageCount a.length)) ∧
      FilesApart (Mmap.effect k t.space sp a reply).kernel := by
  unfold Mmap.effect
  split
  · exact ⟨Frame.refl _ _, apart⟩
  cases reply with
  | failed err =>
    simp only [mmapAddress, Mmap.Choice.resolve, Syscalls.Effect.returning]
    split
    · have f := splitRange cur found (a.addressHint.toNat / BackingStore.pageSize)
        (Range.pageCount a.length) (valid).2
      exact ⟨f.restrict (fun _ _ => trivial), f.filesApart apart⟩
    · exact ⟨Frame.refl _ _, apart⟩
  | failedAfterUnmap err replaces =>
    simp only [mmapAddress, Mmap.Choice.resolve]
    split
    · exact ⟨Frame.refl _ _, apart⟩
    · exact ⟨unmap cur found valid _ _, unmap_filesApart cur found valid _ _ apart⟩
  | allocated addr =>
    simp only [mmapAddress, Mmap.Choice.resolve]
    split
    · exact ⟨Frame.refl _ _, apart⟩
    · have ty : (if a.mappingType == Mmap.Arguments.MAP_SHARED then
          AddressSpace.BackingKind.sharedAnonymous else .privateAnonymous) = .privateAnonymous := by
        rcases flags with h | h <;> simp [Mmap.Arguments.mappingType, Mmap.Arguments.MAP_TYPE,
          Mmap.Arguments.MAP_SHARED, h]
      have down : a.hasFlag Mmap.Arguments.MAP_GROWSDOWN = false := by
        rcases flags with h | h <;> simp [Mmap.Arguments.hasFlag, Mmap.Arguments.MAP_GROWSDOWN, h]
      simp only [Mmap.install, Syscalls.Effect.returning, ty, down]
      exact ⟨fresh cur found valid _ _ _, fresh_filesApart cur found valid _ _ _ alloc apart⟩

theorem munmap {choiceSpace : AddressSpace} (a : Munmap.Arguments) (reply : Munmap.Choice choiceSpace a) :
    Frame k (Munmap.effect k t.space a reply).kernel
      (Outside (a.address.toNat / BackingStore.pageSize) (Range.pageCount a.length)) := by
  cases reply <;> by_cases ok : Munmap.valid a = true <;> simp only [Munmap.effect, ok, ↓reduceIte, Syscalls.Effect.returning]
  · exact unmap cur found valid _ _
  · exact Frame.refl _ _
  · exact (splitRange cur found _ _ (valid).2).restrict (fun _ _ => trivial)
  · exact Frame.refl _ _

theorem munmap_filesApart {choiceSpace : AddressSpace} (a : Munmap.Arguments) (reply : Munmap.Choice choiceSpace a) (apart : FilesApart k) :
    FilesApart (Munmap.effect k t.space a reply).kernel := by
  cases reply <;> by_cases ok : Munmap.valid a = true <;> simp only [Munmap.effect, ok, ↓reduceIte, Syscalls.Effect.returning]
  · exact unmap_filesApart cur found valid _ _ apart
  · exact apart
  · exact (splitRange cur found _ _ (valid).2).filesApart apart
  · exact apart

/-- Every surviving byte after unmapping still has its old location. This
lifts an injectivity assumption on any tracked set, including all addresses. -/
theorem unmap_injective (start count : Nat) (S : Nat → Prop) (inj : Injective k S) :
    Injective (k.unmapPages t.space start count) S := by
  have keep (x cell) (loc : Memory.location (Memory.space (k.unmapPages t.space start count)) x = some cell) :
      Memory.location (Memory.space k) x = some cell := by
    by_cases outside : Outside start count x
    · exact ((unmap cur found valid start count).location outside).symm.trans loc
    · obtain ⟨m, hm, _⟩ := mapping_of_location (p := cell.1) (off := cell.2) loc
      unfold Outside at outside
      rcases valid with ⟨pos,ord⟩
      rw [KernelData.unmapPages, modify_eq cur found, mappingAt?_eq_mappings,
        unmapPages_mapping _ _ _ _ pos ord, ite_eq_right outside] at hm
      contradiction
  intro x y hx hy ne cell lx ly
  exact inj x y hx hy ne cell (keep x cell lx) (keep y cell ly)

theorem munmap_injective {choiceSpace : AddressSpace} (a : Munmap.Arguments) (reply : Munmap.Choice choiceSpace a) (S : Nat → Prop)
    (inj : Injective k S) : Injective (Munmap.effect k t.space a reply).kernel S := by
  cases reply <;> by_cases ok : Munmap.valid a = true <;> simp only [Munmap.effect, ok, ↓reduceIte, Syscalls.Effect.returning]
  · exact unmap_injective cur found valid _ _ S inj
  · exact inj
  · exact ((splitRange cur found _ _ (valid).2).restrict (T := S) (fun _ _ => trivial)).injective inj
  · exact inj

theorem mprotect_location (a : Mprotect.Arguments) (processed x : Nat) :
    Memory.location (Memory.space (Mprotect.protect k t.space a processed)) x =
      Memory.location (Memory.space k) x := by
  rw [Mprotect.protect, modify_eq cur found, space_eq cur found]
  unfold Memory.location AddressSpace.resolve AddressSpace.mappingAt?
  rcases (Regions.protectPages sp _ processed a.permissions (valid).2
    (x / BackingStore.pageSize)).2 with same | changed
  · rw [same]
  · rw [changed]
    cases sp.mapping? (x / BackingStore.pageSize) with
    | none => rfl
    | some m =>
      change (m.backing.map (fun p => (_, p, x % BackingStore.pageSize))).map _ =
        (m.backing.map (fun p => (m, p, x % BackingStore.pageSize))).map _
      cases m.backing <;> rfl

theorem mprotect_injective (a : Mprotect.Arguments) (processed : Nat) (S : Nat → Prop)
    (inj : Injective k S) : Injective (Mprotect.protect k t.space a processed) S := by
  intro x y hx hy ne cell
  rw [mprotect_location cur found valid, mprotect_location cur found valid]
  exact inj x y hx hy ne cell

theorem mprotect (a : Mprotect.Arguments) (processed : Nat) :
    Frame k (Mprotect.protect k t.space a processed)
      (Outside (a.address.toNat / BackingStore.pageSize) processed) := by
  refine ⟨?_, fun _ _ _ _ => rfl, rfl⟩
  intro x outside
  rw [Mprotect.protect, modify_eq cur found, space_eq cur found]
  exact (Regions.protectPages sp _ _ _ (valid).2 _).1 outside

/-- New write access must target pages outside tmpfs. The condition is vacuous
when removing write access, and is local to the processed interval otherwise. -/
theorem mprotect_filesApart (a : Mprotect.Arguments) (processed : Nat) (apart : FilesApart k)
    (safe : a.permissions.write = true → ∀ x, ¬Outside (a.address.toNat / BackingStore.pageSize) processed x →
      ∀ m p, sp.mappingAt? x = some m → m.backing = some p → p ∉ k.fileSystem.pages) :
    FilesApart (Mprotect.protect k t.space a processed) := by
  intro x m p hm hw hb
  change p ∉ k.fileSystem.pages
  rw [Mprotect.protect, modify_eq cur found] at hm
  have h := Regions.protectPages sp (a.address.toNat / BackingStore.pageSize) processed
    a.permissions (valid).2 (x / BackingStore.pageSize)
  have prev (old : sp.mappingAt? x = some m) : p ∉ k.fileSystem.pages :=
    apart x m p (by rw [space_eq cur found]; exact old) hw hb
  by_cases out : Outside (a.address.toNat / BackingStore.pageSize) processed x
  · exact prev ((h.1 out).symm.trans hm)
  · rcases h.2 with same | update
    · exact prev (same.symm.trans hm)
    · have old := update.symm.trans hm
      cases was : sp.mapping? (x / BackingStore.pageSize) with
      | none => rw [was] at old; contradiction
      | some v => rw [was] at old; cases old; exact safe hw x out v p was hb

omit cur valid in
private theorem modified_space (f : AddressSpace → AddressSpace) :
    (k.modifySpace t.space f).space? t.space = some (f sp) := by
  change (k.spaces.modify t.space f)[t.space]? = _
  rw [Std.TreeMap.getElem?_modify_self, show k.spaces[t.space]? = some sp from found]; rfl

theorem brkShrink (newPage count : Nat) (br : AddressSpace.ProgramBreak) :
    let mid := k.unmapPages t.space newPage count
    Frame k (mid.modifySpace t.space fun s => {s with programBreak := br}) (Outside newPage count) :=
  (unmap cur found valid newPage count).trans
    (brkSet (k := k.unmapPages t.space newPage count) (by exact cur)
      (modified_space found _) br _) (Nat.le_refl _)

theorem brkGrow (oldPage count : Nat) (br : AddressSpace.ProgramBreak) :
    let mid := k.mapFreshPages t.space oldPage count ⟨true, true, false⟩
    Frame k (mid.modifySpace t.space fun s => {s with programBreak := br}) (Outside oldPage count) := by
  let perm : AddressSpace.Permissions := ⟨true,true,false⟩
  let mid := k.mapFreshPages t.space oldPage count perm
  have post := Musl.InitTls.mapFresh_current cur found oldPage count perm
  have task : mid.currentTask? = some t := cur
  have selected := post.1
  change mid.currentTask?.bind _ = _ at selected
  rw [task, Option.bind_some] at selected
  exact (fresh cur found valid oldPage count perm).trans (brkSet task selected br _)
    (show k.backing.nextPage ≤ k.backing.nextPage + count from Nat.le_add_right _ _)

/-- Include all newly mapped bytes in the tracked set. Fresh backing starts
at nextPage, above every old backing page, including for MAP_FIXED. -/
theorem fresh_injective (start count : Nat) (perm : AddressSpace.Permissions) (S : Nat → Prop)
    (alloc : Allocated k) (inj : Injective k S) :
    Injective (k.mapFreshPages t.space start count perm) (fun x => S x ∨ ¬Outside start count x) := by
  let mid := k.mapFreshPages t.space start count perm
  have frame := fresh cur found valid start count perm
  have newLoc (x) (inside : ¬Outside start count x) :
      Memory.location (Memory.space mid) x =
        some (k.backing.nextPage + (x / BackingStore.pageSize - start), x % BackingStore.pageSize) := by
    unfold Outside at inside
    have installed := (Musl.InitTls.mapFresh_current cur found start count perm).1
    change Memory.location ((mid.currentSpace?).getD default) x = _
    rw [installed, Option.getD_some]
    apply LinuxUserProofs.Memory.location_of_mapping
    · exact Musl.InitTls.fresh_mapping_new (by omega) (by omega) (by omega)
    · rfl
  intro x y hx hy ne cell lx ly
  by_cases ox : Outside start count x <;> by_cases oy : Outside start count y
  · exact inj x y (hx.resolve_right (fun h => h ox)) (hy.resolve_right (fun h => h oy)) ne cell
      ((frame.location ox).symm.trans lx) ((frame.location oy).symm.trans ly)
  · obtain rfl := Option.some.inj ((newLoc y oy).symm.trans ly)
    exact (Nat.not_lt_of_ge (Nat.le_add_right _ _)) (alloc.mapped x _ _ ((frame.location ox).symm.trans lx))
  · obtain rfl := Option.some.inj ((newLoc x ox).symm.trans lx)
    exact (Nat.not_lt_of_ge (Nat.le_add_right _ _)) (alloc.mapped y _ _ ((frame.location oy).symm.trans ly))
  · have eq := Option.some.inj (((newLoc x ox).symm.trans lx).trans (ly.symm.trans (newLoc y oy)))
    obtain ⟨pages, offsets⟩ := Prod.mk.inj eq
    change k.backing.nextPage + (x / BackingStore.pageSize - start) =
      k.backing.nextPage + (y / BackingStore.pageSize - start) at pages
    change x % BackingStore.pageSize = y % BackingStore.pageSize at offsets
    unfold Outside at ox oy
    have quot : x / BackingStore.pageSize = y / BackingStore.pageSize := by
      have d := Nat.add_left_cancel pages
      calc
        _ = x / BackingStore.pageSize - start + start := (Nat.sub_add_cancel (by omega)).symm
        _ = y / BackingStore.pageSize - start + start := by rw [d]
        _ = _ := Nat.sub_add_cancel (by omega)
    apply ne
    calc
      _ = x % BackingStore.pageSize + BackingStore.pageSize * (x / BackingStore.pageSize) :=
        (Nat.mod_add_div _ _).symm
      _ = _ := by rw [offsets, quot, Nat.mod_add_div]

omit cur found valid in
private theorem available_le (s : AddressSpace) (a : Mprotect.Arguments) :
    Mprotect.availablePages s a ≤ Range.pageCount a.length := by
  unfold Mprotect.availablePages mappedPrefix
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  apply List.foldlRecOn (motive := fun n => n ≤ Range.pageCount a.length)
  · omega
  · intro n ih e _
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      omega
    · exact ih

/-- All defined mprotect replies, including a changed prefix followed by
ENOMEM and uncertain splits at both ends of the entire request. -/
theorem mprotect_effect (a : Mprotect.Arguments) (reply : RangeChoice (Mprotect.availablePages sp a) (Mprotect.mayFailWith a))
    {effect : Syscalls.Effect} (takes : Mprotect.effect k t.space sp a reply = effect)
    (apart : FilesApart k)
    (safe : a.permissions.write = true → ∀ x, ¬Outside (a.address.toNat / BackingStore.pageSize)
      (Range.pageCount a.length) x → ∀ m p, sp.mappingAt? x = some m →
        m.backing = some p → p ∉ k.fileSystem.pages) :
    Frame k effect.kernel (Outside (a.address.toNat / BackingStore.pageSize) (Range.pageCount a.length)) ∧
      FilesApart effect.kernel := by
  let start := a.address.toNat / BackingStore.pageSize
  let n := Range.pageCount a.length
  have update (i : Nat) (bounded : i ≤ n) :
      Frame k (Mprotect.protect k t.space a i) (Outside start n) ∧
        FilesApart (Mprotect.protect k t.space a i) := by
    have sub (x) : Outside start n x → Outside start i x := by unfold Outside; omega
    exact ⟨(mprotect cur found valid a i).restrict sub,
      mprotect_filesApart cur found valid a i apart (fun hp x inside => safe hp x (fun h => inside (sub x h)))⟩
  unfold Mprotect.effect at takes
  split at takes
  · cases takes; exact ⟨Frame.refl _ _, apart⟩
  split at takes
  · cases takes; exact ⟨Frame.refl _ _, apart⟩
  cases reply with
  | complete =>
    cases takes
    exact update _ (available_le sp a)
  | failed err processed =>
    cases takes
    have h := update processed.val (Nat.le_trans processed.property (available_le sp a))
    dsimp only [Syscalls.Effect.returning]
    split
    · let mid := Mprotect.protect k t.space a processed.val
      have selected := modified_space found (·.protectPages start processed.val a.permissions)
      have full := splitRange (k := mid) (by exact cur) selected start n
        (Regions.protectOrdered sp _ _ _ (valid).2)
      exact ⟨h.1.trans (full.restrict (fun _ _ => trivial)) (Nat.le_refl _), full.filesApart h.2⟩
    · exact h

theorem brkShrink_filesApart (newPage count : Nat) (br : AddressSpace.ProgramBreak)
    (apart : FilesApart k) :
    let mid := k.unmapPages t.space newPage count
    FilesApart (mid.modifySpace t.space fun s => {s with programBreak := br}) :=
  (brkSet (k := k.unmapPages t.space newPage count) (by exact cur)
    (modified_space found _) br _).filesApart (unmap_filesApart cur found valid _ _ apart)

theorem brkGrow_filesApart (oldPage count : Nat) (br : AddressSpace.ProgramBreak)
    (allocated : Allocated k) (apart : FilesApart k) :
    let mid := k.mapFreshPages t.space oldPage count ⟨true,true,false⟩
    FilesApart (mid.modifySpace t.space fun s => {s with programBreak := br}) := by
  let perm : AddressSpace.Permissions := ⟨true,true,false⟩
  let mid := k.mapFreshPages t.space oldPage count perm
  have task : mid.currentTask? = some t := cur
  have selected := (Musl.InitTls.mapFresh_current cur found oldPage count perm).1
  change mid.currentTask?.bind _ = _ at selected
  rw [task, Option.bind_some] at selected
  exact (brkSet task selected br _).filesApart (fresh_filesApart cur found valid _ _ perm allocated apart)

end SyscallUpdates
end ProvableZdr.Llama2c.Basic.Space
