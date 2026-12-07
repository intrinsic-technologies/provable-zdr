import ProvableZdr.Gate.Proof.Machine.KernelFrame.Stores
import ProvableZdr.Gate.Proof.Machine.Quiet.Footprint
import ProvableZdr.Gate.Proof.Machine.Quiet.Unshared
import ProvableZdr.Gate.Proof.Files.PrivateReturn
import LinuxUserProofs.Memory.BackingStore
import LinuxUserProofs.Memory.Location
import LinuxUserProofs.VM.UserCopy
import LinuxUserProofs.VM.LoadImage
import LinuxUserProofs.VM.ImagePages

/-! # Kernel stores keep the file pages sealed

The kernel's user-memory stores (`KernelFrame.StoreEdits`) are copies of private file pages
(`KernelData.copyFilePage`, which fills a fresh backing page and points the virtual page at it)
and in-place writes (`AddressSpace.writeBytes`, which refuses a range where a page still shows its
file). Under `FilePagesSealed`, neither changes the filesystem tree or a byte of a file page, and
both keep the pages sealed (`sealed_stores`, the input `Quiet.Retry.SealedStores`). -/

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

/-- A store leaves the tree and the file bytes, and keeps the pages sealed. -/
def SealedFrame (k u : KernelData) : Prop :=
  FilePagesSealed k → Files.InodeFrame k u ∧ FilePagesSealed u

theorem SealedFrame.refl (k : KernelData) : SealedFrame k k := fun sealed => ⟨.refl k, sealed⟩

theorem SealedFrame.trans {k m u : KernelData} (a : SealedFrame k m) (b : SealedFrame m u) :
    SealedFrame k u := fun sealed =>
  let ⟨one, sealed⟩ := a sealed
  let ⟨two, sealed⟩ := b sealed
  ⟨one.trans two, sealed⟩

/-! ## In-place writes -/

/-- No page of a range for which `showsFileIn` is false shows its file. -/
theorem noFilePages_of_showsFileIn {sp : AddressSpace} {a n : Nat}
    (h : sp.showsFileIn a n = false) (pos : n ≠ 0) : VM.NoFilePages sp a n := by
  have scan (count page : Nat) (hgo : AddressSpace.showsFileIn.go sp page count = false) :
      ∀ q, page ≤ q → q < page + count → ∀ m, sp.mapping? q = some m → m.showsFile = false := by
    induction count generalizing page with
    | zero => intro q lo hi; omega
    | succ count ih =>
      rw [AddressSpace.showsFileIn.go, Bool.or_eq_false_iff] at hgo
      intro q lo hi m hm
      by_cases eq : q = page
      · subst eq
        simpa [hm] using hgo.1
      · exact ih (page + 1) hgo.2 q (by omega) (by omega) m hm
  have hgo : AddressSpace.showsFileIn.go sp (a / BackingStore.pageSize)
      (BackingStore.pagesSpanned a n) = false := by
    simpa [AddressSpace.showsFileIn, pos] using h
  intro page lo hi m hm
  exact scan _ _ hgo page lo (by unfold BackingStore.pagesSpanned; omega) m hm

/-- A byte written through a page that does not show its file leaves every file byte. -/
private theorem writeByte_keeps {k : KernelData} {space : AddressSpace} {id : AddressSpaceId}
    (found : k.space? id = some space) (sealed : FilePagesSealed k) {x : Nat}
    (shows : ∀ m, space.mapping? (x / BackingStore.pageSize) = some m → m.showsFile = false)
    (acc : BackingStore) (v : UInt8) {p off : Nat} (hp : p ∈ k.fileSystem.pages)
    (hoff : off < BackingStore.pageSize) :
    (space.writeByte acc x v).read p off = acc.read p off := by
  unfold AddressSpace.writeByte
  cases res : space.resolve x with
  | none => rfl
  | some tup =>
    obtain ⟨m, pg, o⟩ := tup
    dsimp only
    unfold AddressSpace.resolve AddressSpace.mappingAt? at res
    cases mapped : space.mapping? (x / BackingStore.pageSize) with
    | none => simp [mapped] at res
    | some m' =>
      cases backed : m'.backing with
      | none => simp [mapped, backed] at res
      | some bp =>
        simp only [mapped, backed, Option.bind_some, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at res
        obtain ⟨rfl, rfl, rfl⟩ := res
        have ne : bp ≠ p := fun eq => by
          have shown := sealed.views id space found _ m' bp mapped backed (eq ▸ hp)
          rw [shows m' mapped] at shown
          cases shown
        rw [Memory.read_write _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) hoff]
        exact ite_eq_right (fun same => ne (congrArg Prod.fst same))

/-- **`StoreEdits.backing`.** A kernel write in place into the current space keeps the tree and
the file bytes, and the pages sealed: `writeBytes` writes only pages that do not show their file,
which the sealed views keep off the file pages. -/
theorem sealed_backing {k : KernelData} {b : BackingStore} {space : AddressSpace} {addr : Nat}
    {bytes : List UInt8} (cur : k.currentSpace? = some space)
    (written : space.writeBytes k.backing addr bytes = some b) :
    SealedFrame k { k with backing := b } := by
  intro sealed
  obtain ⟨t, _, found⟩ := Option.bind_eq_some_iff.mp cur
  have next := VM.writeBytes_nextPage written
  refine ⟨⟨rfl, ?_⟩, sealed.same rfl (by first | exact next | exact next.symm) rfl⟩
  intro p hp off hoff
  unfold AddressSpace.writeBytes at written
  simp only [Option.bind_eq_bind, guard] at written
  split at written
  · rename_i ok
    simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at written
    subst written
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at ok
    by_cases empty : bytes.length = 0
    · rw [List.length_eq_zero_iff.mp empty]
      rfl
    have clean := noFilePages_of_showsFileIn ok.2 empty
    have fold : ∀ (l : List (UInt8 × Nat)) (acc : BackingStore), (∀ e ∈ l, e.2 < bytes.length) →
        (l.foldl (fun backing (byte, offset) => space.writeByte backing (addr + offset) byte)
          acc).read p off = acc.read p off := by
      intro l
      induction l with
      | nil => intro acc _; rfl
      | cons e rest ih =>
        intro acc inside
        rw [List.foldl_cons, ih _ (fun e' he' => inside e' (List.mem_cons_of_mem _ he'))]
        have lt := inside e List.mem_cons_self
        apply writeByte_keeps found sealed _ acc e.1 hp hoff
        intro m hm
        exact clean _ (Nat.div_le_div_right (by omega)) (Nat.div_le_div_right (by omega)) m hm
    exact fold _ k.backing (fun e he => by have := List.snd_lt_of_mem_zipIdx he; omega)
  · simp [failure] at written

/-! ## Copies of file pages -/

/-- **`StoreEdits.page`.** A private copy of a file page fills the allocator's next page and points
the virtual page at it: the file pages lie below that page, so their bytes stay, and the new
mapping names a page no file holds. -/
theorem sealed_page {k u : KernelData} {id : AddressSpaceId} {n : Nat}
    (copied : k.copyFilePage id n = some u) : SealedFrame k u := by
  intro sealed
  unfold KernelData.copyFilePage at copied
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at copied
  obtain ⟨sp, found, ⟨mapping, b⟩, made, eq⟩ := copied
  cases eq
  unfold AddressSpace.copyFilePage at made
  split at made <;> try contradiction
  split at made <;> try contradiction
  simp only [Option.some.injEq, Prod.mk.injEq] at made
  obtain ⟨rfl, rfl⟩ := made
  have below : ∀ p ∈ k.fileSystem.pages, p ≠ k.backing.nextPage := fun p hp eq =>
    Nat.lt_irrefl _ (eq ▸ sealed.allocated p hp)
  refine ⟨⟨rfl, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p hp off hoff
    show (BackingStore.copyPage _ _ _).read p off = _
    rw [LinuxUserProofs.Memory.read_copyPage]
    have same : (p * BackingStore.pageSize + off) / BackingStore.pageSize = p := by
      rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hoff, Nat.add_zero]
    rw [same, ite_eq_right (show ¬ p = (k.backing.allocate 1).1 from below p hp)]
    rfl
  · intro p hp
    have := sealed.allocated p hp
    exact Nat.lt_succ_of_lt this
  · intro j space' found' q data bp stored backed mem start region member lo hi
    by_cases hj : id = j
    · subst hj
      have found0 : k.spaces[id]? = some sp := found
      simp only [KernelData.space?, KernelData.modifySpace, Std.TreeMap.get?_eq_getElem?,
        Std.TreeMap.getElem?_modify_self, found0, Option.map_some, Option.some.injEq] at found'
      subst found'
      by_cases hq : n = q
      · subst hq
        simp only [AddressSpace.setPage, Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_modify_self] at stored
        cases h : sp.pages[n]? with
        | none => simp [h] at stored
        | some _ =>
          simp only [h, Option.map_some, Option.some.injEq] at stored
          subst stored
          simp only [AddressSpace.Page.ofMapping, BackingStore.allocate, Option.some.injEq] at backed
          subst backed
          exact absurd rfl (below _ mem)
      · have stored' : sp.pages.get? q = some data := by
          simpa [AddressSpace.setPage, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify,
            hq] using stored
        exact sealed.covered id sp found q data bp stored' backed mem start region member lo hi
    · have same : k.space? j = some space' := by
        simpa [KernelData.space?, KernelData.modifySpace, Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_modify, hj] using found'
      exact sealed.covered j space' same q data bp stored backed mem start region member lo hi
  · intro j space' found' q data bp stored backed
    by_cases hj : id = j
    · subst hj
      have found0 : k.spaces[id]? = some sp := found
      simp only [KernelData.space?, KernelData.modifySpace, Std.TreeMap.get?_eq_getElem?,
        Std.TreeMap.getElem?_modify_self, found0, Option.map_some, Option.some.injEq] at found'
      subst found'
      by_cases hq : n = q
      · subst hq
        simp only [AddressSpace.setPage, Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_modify_self] at stored
        cases h : sp.pages[n]? with
        | none => simp [h] at stored
        | some _ =>
          simp only [h, Option.map_some, Option.some.injEq] at stored
          subst stored
          simp only [AddressSpace.Page.ofMapping, BackingStore.allocate, Option.some.injEq] at backed
          subst backed
          exact Nat.lt_succ_self _
      · have stored' : sp.pages.get? q = some data := by
          simpa [AddressSpace.setPage, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify,
            hq] using stored
        exact Nat.lt_succ_of_lt (sealed.stored id sp found q data bp stored' backed)
    · have same : k.space? j = some space' := by
        simpa [KernelData.space?, KernelData.modifySpace, Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_modify, hj] using found'
      exact Nat.lt_succ_of_lt (sealed.stored j space' same q data bp stored backed)
  · intro j space' found'
    by_cases hj : id = j
    · subst hj
      have found0 : k.spaces[id]? = some sp := found
      simp only [KernelData.space?, KernelData.modifySpace, Std.TreeMap.get?_eq_getElem?,
        Std.TreeMap.getElem?_modify_self, found0, Option.map_some, Option.some.injEq] at found'
      subst found'
      exact sealed.disjoint id sp found
    · have same : k.space? j = some space' := by
        simpa [KernelData.space?, KernelData.modifySpace, Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_modify, hj] using found'
      exact sealed.disjoint j space' same
  · intro j space' found'
    by_cases hj : id = j
    · subst hj
      have found0 : k.spaces[id]? = some sp := found
      simp only [KernelData.space?, KernelData.modifySpace, Std.TreeMap.get?_eq_getElem?,
        Std.TreeMap.getElem?_modify_self, found0, Option.map_some, Option.some.injEq] at found'
      subst found'
      exact sealed.unshared id sp found
    · have same : k.space? j = some space' := by
        simpa [KernelData.space?, KernelData.modifySpace, Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_modify, hj] using found'
      exact sealed.unshared j space' same

/-! ## Every kernel store -/

/-- **`Quiet.Retry.SealedStores`.** Every kernel store keeps the tree and the file bytes, and the
pages sealed. -/
theorem sealed_stores {k u : KernelData} (h : StoreEdits k u) : SealedFrame k u := by
  induction h with
  | refl k => exact .refl k
  | page copied => exact sealed_page copied
  | backing cur written => exact sealed_backing cur written
  | trans _ _ one two => exact one.trans two


/-! ## Stack growth -/

/-- A private file kind. -/
def IsPF (kind : AddressSpace.BackingKind) : Prop := ∃ file, kind = .privateFile file

theorem IsPF.advance (kind : AddressSpace.BackingKind) (n : Nat) : IsPF (kind.advance n) ↔ IsPF kind := by
  cases kind <;> simp [IsPF, AddressSpace.BackingKind.advance]

/-- A piece of a region outside an interval has the region's kind, advanced. -/
private theorem outside_kind {O q : AddressSpace.Region} {f start count k : Nat}
    (h : (k, q) ∈ O.outside f start count) : IsPF q.kind ↔ IsPF O.kind := by
  unfold AddressSpace.Region.outside at h
  by_cases hd : f + O.pageCount ≤ start ∨ start + count ≤ f
  · have : (decide (f + O.pageCount ≤ start) || decide (start + count ≤ f)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hd
    simp only [this, ite_true, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact Iff.rfl
  · have : (decide (f + O.pageCount ≤ start) || decide (start + count ≤ f)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [this, Bool.false_eq_true, ite_false, List.mem_append] at h
    rcases h with h | h
    · split at h
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        exact IsPF.advance _ _
      · exact nomatch h
    · split at h
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        exact IsPF.advance _ _
      · exact nomatch h

/-- Every region of `b` that covers a page outside `[start, start + count)` lies, there, in a
region of `a` whose private file kind it keeps. -/
def Refines (a b : AddressSpace) (start count : Nat) : Prop :=
  ∀ s r, (s, r) ∈ b.regions.toList → ∀ q, s ≤ q → q < s + r.pageCount → (q < start ∨ start + count ≤ q) →
    ∃ s' r', (s', r') ∈ a.regions.toList ∧ s' ≤ q ∧ q < s' + r'.pageCount ∧ (IsPF r'.kind → IsPF r.kind)

theorem Refines.refl (a : AddressSpace) (start count : Nat) : Refines a a start count :=
  fun s r mem _ lo hi _ => ⟨s, r, mem, lo, hi, id⟩

theorem Refines.trans {a b c : AddressSpace} {start count : Nat} (ab : Refines a b start count)
    (bc : Refines b c start count) : Refines a c start count := by
  intro s r mem q lo hi apart
  obtain ⟨s', r', mem', lo', hi', pf⟩ := bc s r mem q lo hi apart
  obtain ⟨s'', r'', mem'', lo'', hi'', pf'⟩ := ab s' r' mem' q lo' hi' apart
  exact ⟨s'', r'', mem'', lo'', hi'', pf ∘ pf'⟩

/-- Mapping a region keeps, outside it, pieces of the earlier regions. -/
theorem mapRegion_refines (sp : AddressSpace) (start : Nat) (R : AddressSpace.Region)
    (pageAt : Nat → AddressSpace.Page) (hc : R.pageCount ≠ 0) :
    Refines sp (sp.mapRegion start R pageAt) start R.pageCount := by
  intro s r mem q lo hi apart
  rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some, VM.mapRegion_regions _ _ _ _ hc,
    Std.TreeMap.getElem?_insert] at mem
  split at mem
  · rename_i same
    cases mem
    have := Nat.compare_eq_eq.mp same
    omega
  · rcases VM.getElem?_foldl_insert _ _ mem with piece | empty
    · obtain ⟨⟨f, O⟩, source, piece⟩ := List.mem_flatMap.mp piece
      dsimp only at piece
      obtain ⟨_, flo, fhi, _⟩ := VM.mem_outside piece
      exact ⟨f, O, source, by omega, by omega, (outside_kind piece).mpr⟩
    · simp at empty

/-- `StackGrowth.grow`'s merge of the new region with the stack's region above it. -/
def growMerge (start count : Nat) (space : AddressSpace) : AddressSpace :=
  match space.regions.get? start, space.regions.get? (start + count) with
  | some added, some previous =>
    let added := { added with wipeOnFork := previous.wipeOnFork }
    if !added.mayMerge previous then space else
    let extended := { added with pageCount := count + previous.pageCount }
    { space with regions := (space.regions.erase (start + count)).insert start extended }
  | _, _ => space

theorem growMerge_pages (start count : Nat) (space : AddressSpace) :
    (growMerge start count space).pages = space.pages := by
  unfold growMerge
  split
  · dsimp only
    split <;> rfl
  · rfl

/-- The merged region covers the new pages and, above them, exactly the stack's region, whose kind
the new region's continues. -/
theorem growMerge_refines (space : AddressSpace) (start count : Nat) :
    Refines space (growMerge start count space) start count := by
  unfold growMerge
  split
  · rename_i added previous _ gotPrevious
    dsimp only
    split
    · exact .refl _ _ _
    · rename_i merges
      have mm : ({ added with wipeOnFork := previous.wipeOnFork } : AddressSpace.Region).mayMerge
          previous = true := by simpa using merges
      simp only [AddressSpace.Region.mayMerge, Bool.and_eq_true, beq_iff_eq] at mm
      intro s r member q lo hi apart
      rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some, Std.TreeMap.getElem?_insert] at member
      split at member
      · rename_i same
        have hs := Nat.compare_eq_eq.mp same
        simp only [Option.some.injEq] at member
        subst member hs
        simp only at hi
        refine ⟨start + count, previous, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr ?_,
          by omega, by omega, ?_⟩
        · simpa [Std.TreeMap.get?_eq_getElem?] using gotPrevious
        · intro pf
          rw [← mm.2] at pf
          exact (IsPF.advance _ _).mp pf
      · rw [Std.TreeMap.getElem?_erase] at member
        split at member
        · contradiction
        · exact ⟨s, r, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr member, lo, hi, id⟩
  · exact .refl _ _ _

open LinuxUserProofs.Memory.Regions in
/-- The merge keeps every region nonempty and the regions disjoint in key order, when the region
at `start` spans the `count` new pages. -/
theorem growMerge_disjoint (space : AddressSpace) (start count : Nat)
    (pos : ∀ e ∈ space.regions.toList, 0 < e.2.pageCount)
    (ord : space.regions.toList.Pairwise (fun l r => l.1 + l.2.pageCount ≤ r.1))
    (added : ∀ R, space.regions.get? start = some R → R.pageCount = count) :
    (∀ e ∈ (growMerge start count space).regions.toList, 0 < e.2.pageCount) ∧
      (growMerge start count space).regions.toList.Pairwise (fun l r => l.1 + l.2.pageCount ≤ r.1) := by
  unfold growMerge
  split
  · rename_i a p ga gp
    dsimp only
    split
    · exact ⟨pos, ord⟩
    · have ac := added a ga
      have amem : (start, a) ∈ space.regions.toList :=
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr (by simpa [Std.TreeMap.get?_eq_getElem?] using ga)
      have pmem : (start + count, p) ∈ space.regions.toList :=
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr (by simpa [Std.TreeMap.get?_eq_getElem?] using gp)
      have apos : 0 < a.pageCount := pos _ amem
      have erased : ∀ e : Nat × AddressSpace.Region, e ∈ (space.regions.erase (start + count)).toList ↔
          e.1 ≠ start + count ∧ e ∈ space.regions.toList := by
        rintro ⟨key, v⟩
        rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some, Std.TreeMap.mem_toList_iff_getElem?_eq_some,
          Std.TreeMap.getElem?_erase]
        by_cases h : start + count = key
        · subst h
          simp
        · have hc : compare (start + count) key ≠ .eq := fun c => h (Nat.compare_eq_eq.mp c)
          simp only [hc, ite_false]
          exact ⟨fun x => ⟨fun e => h e.symm, x⟩, fun x => x.2⟩
      constructor
      · intro e mem
        rcases (insert_regions_member _ start _ e).mp mem with rfl | ⟨_, old⟩
        · show 0 < count + p.pageCount
          omega
        · exact pos e ((erased e).mp old).2
      · apply Std.TreeMap.ordered_keys_toList.imp_of_mem
        intro l r lm rm before
        have before : l.1 < r.1 := Nat.compare_eq_lt.mp before
        rcases (insert_regions_member _ start _ l).mp lm with rfl | ⟨_, lold⟩ <;>
          rcases (insert_regions_member _ start _ r).mp rm with rfl | ⟨_, rold⟩
        · exact absurd before (Nat.lt_irrefl _)
        · obtain ⟨rk, rold⟩ := (erased r).mp rold
          have h1 := ordered_region_before _ ord (start, a) r amem rold before
          have h1' : start + count ≤ r.1 := by simp only at h1; omega
          have h2 := ordered_region_before _ ord (start + count, p) r pmem rold
            (by simp only; omega)
          show start + (count + p.pageCount) ≤ r.1
          simp only at h2
          omega
        · obtain ⟨_, lold⟩ := (erased l).mp lold
          exact ordered_region_before _ ord l (start, a) lold amem before
        · exact ordered_region_before _ ord l r ((erased l).mp lold).2 ((erased r).mp rold).2 before
  · exact ⟨pos, ord⟩

open LinuxUserProofs.Memory.Regions in
/-- The merge keeps every region's kind or continues the new region's. -/
theorem growMerge_unshared (space : AddressSpace) (start count : Nat) (h : RegionsUnshared space) :
    RegionsUnshared (growMerge start count space) := by
  unfold growMerge
  split
  · rename_i a p ga gp
    dsimp only
    split
    · exact h
    · have amem : (start, a) ∈ space.regions.toList :=
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr (by simpa [Std.TreeMap.get?_eq_getElem?] using ga)
      intro e mem
      rcases (insert_regions_member _ start _ e).mp mem with rfl | ⟨_, old⟩
      · exact h (start, a) amem
      · rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some, Std.TreeMap.getElem?_erase] at old
        split at old
        · contradiction
        · exact h e (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr old)
  · exact h

/-- The backing store after a growth of `count` pages: fresh zeroed pages at the old cursor. -/
def grownBacking (k : KernelData) (count : Nat) : BackingStore :=
  BackingStore.clearPages { k.backing with nextPage := k.backing.nextPage + count } k.backing.nextPage count

theorem grow_eq (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (perm : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (hc : count ≠ 0) :
    StackGrowth.grow k id start count perm kind =
      ({ k with backing := grownBacking k count }.modifySpace id
        (·.mapPages start k.backing.nextPage count perm kind true)).modifySpace id
        (growMerge start count) := by
  unfold StackGrowth.grow
  simp only [beq_iff_eq, hc, ite_false]
  rfl

private theorem space?_modifySpace (k : KernelData) (id j : AddressSpaceId)
    (f : AddressSpace → AddressSpace) :
    (k.modifySpace id f).space? j = if id = j then (k.space? j).map f else k.space? j := by
  by_cases h : id = j
  · subst h
    simp [KernelData.space?, KernelData.modifySpace, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_modify_self]
  · simp [KernelData.space?, KernelData.modifySpace, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_modify, h]

/-- **`StackGrowth.grow`.** Growing a stack maps fresh zeroed pages above the allocator's old
cursor and may merge the new region with the stack's: the file pages lie below the cursor, so
their bytes stay; the new pages name no file page; and every region covering an older page lies,
there, in a region that covered it before, of the same private-file kind. -/
theorem sealed_grow (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (perm : AddressSpace.Permissions) (kind : AddressSpace.BackingKind)
    (nk : FilePagesSealed k → ∀ page w, kind ≠ .sharedFile page w) :
    SealedFrame k (StackGrowth.grow k id start count perm kind) := by
  intro sealed
  by_cases hc : count = 0
  · have same : StackGrowth.grow k id start count perm kind = k := by
      simp [StackGrowth.grow, hc]
    rw [same]
    exact ⟨.refl k, sealed⟩
  rw [grow_eq k id start count perm kind hc]
  refine ⟨⟨rfl, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p hp off hoff
    show (BackingStore.clearPages _ _ _).read p off = _
    rw [LinuxUserProofs.Memory.read_clearPages]
    have old := sealed.allocated p hp
    have below : p * BackingStore.pageSize + off < k.backing.nextPage * BackingStore.pageSize := by
      calc
        _ < p * BackingStore.pageSize + BackingStore.pageSize := Nat.add_lt_add_left hoff _
        _ = (p + 1) * BackingStore.pageSize := (Nat.succ_mul _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ old
    rw [ite_eq_left (Or.inl below)]
    rfl
  · intro p hp
    exact Nat.lt_of_lt_of_le (sealed.allocated p hp) (Nat.le_add_right _ count)
  · intro j space' found' q data bp stored backed mem s r member lo hi
    rw [space?_modifySpace, space?_modifySpace] at found'
    by_cases hj : id = j
    · subst hj
      simp only [ite_true] at found'
      change ((k.space? id).map (·.mapPages start k.backing.nextPage count perm kind true)).map
        (growMerge start count) = some space' at found'
      cases hsp : k.space? id with
      | none => rw [hsp] at found'; cases found'
      | some sp =>
        rw [hsp] at found'
        simp only [Option.map_some, Option.some.injEq] at found'
        subst found'
        have hR : ({ pageCount := count, permissions := perm, kind := kind, growsDown := true } :
            AddressSpace.Region).pageCount ≠ 0 := hc
        have r1 : Refines sp (sp.mapPages start k.backing.nextPage count perm kind true) start count :=
          mapRegion_refines sp start _
            (fun offset => ({ backing := some (k.backing.nextPage + offset) } : AddressSpace.Page)) hR
        have pageAt : (sp.mapPages start k.backing.nextPage count perm kind true).pages[q]? =
            if start ≤ q ∧ q < start + count then
              some ({ backing := some (k.backing.nextPage + (q - start)) } : AddressSpace.Page)
            else sp.pages[q]? :=
          VM.mapRegion_pages sp start _
            (fun offset => ({ backing := some (k.backing.nextPage + offset) } : AddressSpace.Page)) hR q
        rw [growMerge_pages, Std.TreeMap.get?_eq_getElem?, pageAt] at stored
        split at stored
        · simp only [Option.some.injEq] at stored
          subst stored
          simp only [Option.some.injEq] at backed
          subst backed
          exact absurd (sealed.allocated _ mem) (Nat.not_lt.mpr (Nat.le_add_right _ _))
        · rename_i outside
          have apart : q < start ∨ start + count ≤ q := by omega
          obtain ⟨s', r', member', lo', hi', pf⟩ :=
            (r1.trans (growMerge_refines _ start count)) s r member q lo hi apart
          obtain ⟨pf', st⟩ := sealed.covered id sp hsp q data bp
            (by rw [Std.TreeMap.get?_eq_getElem?]; exact stored) backed mem s' r' member' lo' hi'
          exact ⟨pf pf', st⟩
    · simp only [hj, ite_false] at found'
      exact sealed.covered j space' found' q data bp stored backed mem s r member lo hi
  · intro j space' found' q data bp stored backed
    rw [space?_modifySpace, space?_modifySpace] at found'
    by_cases hj : id = j
    · subst hj
      simp only [ite_true] at found'
      change ((k.space? id).map (·.mapPages start k.backing.nextPage count perm kind true)).map
        (growMerge start count) = some space' at found'
      cases hsp : k.space? id with
      | none => rw [hsp] at found'; cases found'
      | some sp =>
        rw [hsp] at found'
        simp only [Option.map_some, Option.some.injEq] at found'
        subst found'
        have hR : ({ pageCount := count, permissions := perm, kind := kind, growsDown := true } :
            AddressSpace.Region).pageCount ≠ 0 := hc
        have pageAt : (sp.mapPages start k.backing.nextPage count perm kind true).pages[q]? =
            if start ≤ q ∧ q < start + count then
              some ({ backing := some (k.backing.nextPage + (q - start)) } : AddressSpace.Page)
            else sp.pages[q]? :=
          VM.mapRegion_pages sp start _
            (fun offset => ({ backing := some (k.backing.nextPage + offset) } : AddressSpace.Page)) hR q
        rw [growMerge_pages, Std.TreeMap.get?_eq_getElem?, pageAt] at stored
        split at stored
        · rename_i inside
          simp only [Option.some.injEq] at stored
          subst stored
          simp only [Option.some.injEq] at backed
          subst backed
          show k.backing.nextPage + (q - start) < k.backing.nextPage + count
          exact Nat.add_lt_add_left (by omega) _
        · exact Nat.lt_of_lt_of_le (sealed.stored id sp hsp q data bp
            (by rw [Std.TreeMap.get?_eq_getElem?]; exact stored) backed) (Nat.le_add_right _ count)
    · simp only [hj, ite_false] at found'
      exact Nat.lt_of_lt_of_le (sealed.stored j space' found' q data bp stored backed)
        (Nat.le_add_right _ count)
  · intro j space' found'
    rw [space?_modifySpace, space?_modifySpace] at found'
    by_cases hj : id = j
    · subst hj
      simp only [ite_true] at found'
      change ((k.space? id).map (·.mapPages start k.backing.nextPage count perm kind true)).map
        (growMerge start count) = some space' at found'
      cases hsp : k.space? id with
      | none => rw [hsp] at found'; cases found'
      | some sp =>
        rw [hsp] at found'
        simp only [Option.map_some, Option.some.injEq] at found'
        subst found'
        have hR : ({ pageCount := count, permissions := perm, kind := kind, growsDown := true } :
            AddressSpace.Region).pageCount ≠ 0 := hc
        obtain ⟨pos, ord⟩ := sealed.disjoint id sp hsp
        refine growMerge_disjoint _ start count
          (LinuxUserProofs.Memory.Regions.mapRegion_regions_positive sp start _ _ pos ord)
          (LinuxUserProofs.Memory.Regions.mapRegion_regions_ordered sp start _ _ pos ord) ?_
        intro R got
        unfold AddressSpace.mapPages at got
        rw [Std.TreeMap.get?_eq_getElem?, VM.mapRegion_regions _ _ _ _ hR,
          Std.TreeMap.getElem?_insert_self] at got
        cases got
        rfl
    · simp only [hj, ite_false] at found'
      exact sealed.disjoint j space' found'
  · intro j space' found'
    rw [space?_modifySpace, space?_modifySpace] at found'
    by_cases hj : id = j
    · subst hj
      simp only [ite_true] at found'
      change ((k.space? id).map (·.mapPages start k.backing.nextPage count perm kind true)).map
        (growMerge start count) = some space' at found'
      cases hsp : k.space? id with
      | none => rw [hsp] at found'; cases found'
      | some sp =>
        rw [hsp] at found'
        simp only [Option.map_some, Option.some.injEq] at found'
        subst found'
        obtain ⟨pos, ord⟩ := sealed.disjoint id sp hsp
        exact growMerge_unshared _ start count
          (RegionsUnshared.mapRegion (sealed.unshared id sp hsp) pos ord start _ _ (nk sealed))
    · simp only [hj, ite_false] at found'
      exact sealed.unshared j space' found'

/-- Growing a stack changes only the backing store and the address spaces. -/
theorem noKvm_grow {k : KernelData} (free : VM.NoKvm k) (id : AddressSpaceId) (start count : Nat)
    (perm : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    VM.NoKvm (StackGrowth.grow k id start count perm kind) := by
  unfold StackGrowth.grow
  split
  · exact free
  · exact ⟨free.files, free.vms⟩

end ProvableZdr.Gate.Proof.Quiet.Handlers
