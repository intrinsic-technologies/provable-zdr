import ProvableZdr.Gate.Proof.Machine.Quiet.Footprint
import ProvableZdr.Gate.Proof.Machine.Quiet.Unshared
import ProvableZdr.Gate.Proof.Machine.PrefixExitExec
import LinuxUserProofs.VM.LoadFiles
import ProvableZdr.Gate.LinuxLemmas.LayoutImage

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- Regions of a space are nonempty and disjoint in key order. -/
abbrev RegionsOrdered (sp : AddressSpace) : Prop :=
  (∀ e ∈ sp.regions.toList, 0 < e.2.pageCount) ∧
    sp.regions.toList.Pairwise (fun l r => l.1 + l.2.pageCount ≤ r.1)

theorem RegionsOrdered.mapRegion {sp : AddressSpace} (h : RegionsOrdered sp) (start : Nat)
    (region : AddressSpace.Region) (pageAt : Nat → AddressSpace.Page) :
    RegionsOrdered (sp.mapRegion start region pageAt) :=
  ⟨LinuxUserProofs.Memory.Regions.mapRegion_regions_positive sp start region pageAt h.1 h.2,
    LinuxUserProofs.Memory.Regions.mapRegion_regions_ordered sp start region pageAt h.1 h.2⟩

/-- Every loader image is built by `mapRegion` from an empty space, so its regions are ordered. -/
theorem image_ordered (l : Loader.Layout) (exe : Loader.Executable) (input : Loader.Input)
    (choice : Loader.Choice) (backing : BackingStore) (file : Option FileId)
    (interpreter : Option Loader.Interpreter) :
    RegionsOrdered (l.image exe input choice backing file interpreter).space := by
  have fresh {s : Loader.Image} (h : RegionsOrdered s.space) (start pages : Nat)
      (perms : AddressSpace.Permissions) (runs : List (Nat × List UInt8))
      (kind : AddressSpace.BackingKind) (growsDown : Bool) :
      RegionsOrdered (Loader.mapFresh s start pages perms runs kind growsDown).space := by
    unfold Loader.mapFresh AddressSpace.mapPages
    exact h.mapRegion _ _ _
  have file {e : Loader.Executable} {s : Loader.Image} (h : RegionsOrdered s.space) (seg : Loader.LoadSegment) :
      RegionsOrdered (Loader.mapFile e s seg).space := by
    unfold Loader.mapFile; dsimp only; split
    · exact fresh h ..
    · exact h
  have bss {s : Loader.Image} (h : RegionsOrdered s.space) (seg : Loader.LoadSegment) :
      RegionsOrdered (Loader.mapBss s seg).space := by
    unfold Loader.mapBss; split
    · exact fresh h ..
    · exact h
  have fold : ∀ (e : Loader.Executable) (f : Loader.LoadSegment → Loader.LoadSegment)
      (segs : List Loader.LoadSegment) (s : Loader.Image), RegionsOrdered s.space →
      RegionsOrdered (segs.foldl (fun s seg => Loader.mapSegment e s (f seg)) s).space := by
    intro e f segs
    induction segs with
    | nil => intro s h; exact h
    | cons seg rest ih => intro s h; exact ih _ (bss (file h _) _)
  have none_ : ∀ e, e ∉ ({ backing } : Loader.Image).space.regions.toList := by
    intro e member
    have hit := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    simp at hit
  have empty : RegionsOrdered ({ backing } : Loader.Image).space := by
    refine ⟨fun e member => (none_ e member).elim, ?_⟩
    rw [List.eq_nil_iff_forall_not_mem.mpr none_]
    exact .nil
  unfold Loader.Layout.image
  dsimp only
  cases interpreter with
  | none => exact fold exe _ exe.loads _ (fresh empty ..)
  | some i => exact fold i.elf _ i.elf.loads _ (fold exe _ exe.loads _ (fresh empty ..))

/-- The loader maps the stack and the bss anonymous and private and the segments' file pages as
private ELF images, so no region of an image maps a file shared. -/
theorem image_unshared (l : Loader.Layout) (exe : Loader.Executable) (input : Loader.Input)
    (choice : Loader.Choice) (backing : BackingStore) (file : Option FileId)
    (interpreter : Option Loader.Interpreter) :
    RegionsUnshared (l.image exe input choice backing file interpreter).space := by
  have fresh {s : Loader.Image} (h : RegionsOrdered s.space ∧ RegionsUnshared s.space) (start pages : Nat)
      (perms : AddressSpace.Permissions) (runs : List (Nat × List UInt8))
      (kind : AddressSpace.BackingKind) (growsDown : Bool) (k : NotShared kind) :
      RegionsOrdered (Loader.mapFresh s start pages perms runs kind growsDown).space ∧
        RegionsUnshared (Loader.mapFresh s start pages perms runs kind growsDown).space := by
    unfold Loader.mapFresh AddressSpace.mapPages
    exact ⟨h.1.mapRegion _ _ _, h.2.mapRegion h.1.1 h.1.2 _ _ _ k⟩
  have file {e : Loader.Executable} {s : Loader.Image} (h : RegionsOrdered s.space ∧ RegionsUnshared s.space)
      (seg : Loader.LoadSegment) :
      RegionsOrdered (Loader.mapFile e s seg).space ∧ RegionsUnshared (Loader.mapFile e s seg).space := by
    unfold Loader.mapFile; dsimp only; split
    · exact fresh h _ _ _ _ _ _ (fun _ _ e => by cases e)
    · exact h
  have bss {s : Loader.Image} (h : RegionsOrdered s.space ∧ RegionsUnshared s.space) (seg : Loader.LoadSegment) :
      RegionsOrdered (Loader.mapBss s seg).space ∧ RegionsUnshared (Loader.mapBss s seg).space := by
    unfold Loader.mapBss; split
    · exact fresh h _ _ _ _ _ _ (fun _ _ e => by cases e)
    · exact h
  have fold : ∀ (e : Loader.Executable) (f : Loader.LoadSegment → Loader.LoadSegment)
      (segs : List Loader.LoadSegment) (s : Loader.Image),
      RegionsOrdered s.space ∧ RegionsUnshared s.space →
      RegionsOrdered (segs.foldl (fun s seg => Loader.mapSegment e s (f seg)) s).space ∧
        RegionsUnshared (segs.foldl (fun s seg => Loader.mapSegment e s (f seg)) s).space := by
    intro e f segs
    induction segs with
    | nil => intro s h; exact h
    | cons seg rest ih => intro s h; exact ih _ (bss (file h _) _)
  have none_ : ∀ e, e ∉ ({ backing } : Loader.Image).space.regions.toList := by
    intro e member
    have hit := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    simp at hit
  have empty : RegionsOrdered ({ backing } : Loader.Image).space ∧
      RegionsUnshared ({ backing } : Loader.Image).space := by
    refine ⟨⟨fun e member => (none_ e member).elim, ?_⟩, fun e member => (none_ e member).elim⟩
    rw [List.eq_nil_iff_forall_not_mem.mpr none_]
    exact .nil
  unfold Loader.Layout.image
  dsimp only
  cases interpreter with
  | none => exact (fold exe _ exe.loads _ (fresh empty _ _ _ _ _ _ (fun _ _ e => by cases e))).2
  | some i =>
    exact (fold i.elf _ i.elf.loads _ (fold exe _ exe.loads _ (fresh empty _ _ _ _ _ _ (fun _ _ e => by cases e)))).2

/-- Every page of a layout image is backed below the image's cursor. -/
theorem image_stored (l : Loader.Layout) (exe : Loader.Executable) (input : Loader.Input)
    (choice : Loader.Choice) (backing : BackingStore) (file : Option FileId)
    (interpreter : Option Loader.Interpreter) {q d bp}
    (page : (l.image exe input choice backing file interpreter).space.pages.get? q = some d)
    (back : d.backing = some bp) : bp < (l.image exe input choice backing file interpreter).backing.nextPage := by
  obtain ⟨_, _, _, below⟩ := LinuxLemmas.Layout.image_backing l exe input choice backing file interpreter
  apply below q bp
  rw [Std.TreeMap.get?_eq_getElem?] at page
  rw [page]
  exact back

/-- A layout image keeps the bytes below the cursor it starts from. -/
theorem image_reads_below (l : Loader.Layout) (exe : Loader.Executable) (input : Loader.Input)
    (choice : Loader.Choice) (backing : BackingStore) (file : Option FileId)
    (interpreter : Option Loader.Interpreter) {pb off}
    (low : pb < backing.nextPage) (bound : off < BackingStore.pageSize) :
    (l.image exe input choice backing file interpreter).backing.read pb off = backing.read pb off := by
  obtain ⟨_, below, _, _⟩ := LinuxLemmas.Layout.image_backing l exe input choice backing file interpreter
  exact below pb off low bound

/-- Every loader-built image places its own pages above the inherited file pages. -/
theorem sealed_load {exe input launch choice tid s}
    (loaded : Loader.load P exe input launch choice tid = .ok s) : FilePagesSealed s.external := by
  have inherited := VM.inherited_pages_allocated_of_load loaded
  obtain ⟨interpreter, built⟩ := VM.load_eq_build exe input launch choice tid loaded
  rw [built]
  have lt (p) (used : p ∈ launch.inherited.fileSystem.pages) : p < launch.inherited.backing.nextPage :=
    of_decide_eq_true (List.all_eq_true.mp inherited p used)
  have fresh : LinuxLemmas.ImageBacking launch.inherited.backing (Loader.image exe input launch choice interpreter) :=
    LinuxLemmas.Layout.image_backing ..
  obtain ⟨cursor, _, above, _⟩ := fresh
  have only {id space}
      (atSpace : (Loader.build P exe input launch choice tid interpreter).external.space? id = some space) :
      space = (Loader.image exe input launch choice interpreter).space := by
    change ((∅ : Std.TreeMap AddressSpaceId AddressSpace).insert ⟨0⟩
      (Loader.image exe input launch choice interpreter).space).get? id = some space at atSpace
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at atSpace
    split at atSpace
    · exact (Option.some.inj atSpace).symm
    · simp at atSpace
  refine ⟨fun p used => Nat.lt_of_lt_of_le (lt p used) cursor, ?_, ?_, ?_, ?_⟩
  · intro id space atSpace page data bp atPage backing used
    cases only atSpace
    -- No image page is backed by an inherited file page: the `covered` conclusion is vacuous.
    exfalso
    apply Nat.not_le_of_lt (lt bp used)
    apply above page bp
    rw [← Std.TreeMap.get?_eq_getElem?, atPage]
    exact backing
  · intro id space atSpace q d bp page back
    cases only atSpace
    exact image_stored _ exe input choice _ _ _ page back
  · intro id space atSpace
    cases only atSpace
    exact image_ordered _ exe input choice _ _ _
  · intro id space atSpace
    cases only atSpace
    exact image_unshared _ exe input choice _ _ _

theorem sealed_boot {b s} (loaded : sBoot installed gateElf b = some s) : FilePagesSealed s.external := by
  unfold sBoot at loaded
  rw [Qemu.read_image] at loaded
  exact sealed_load (LinuxLemmas.loadInit_ok (LinuxLemmas.loadInit_ok_of_some loaded))

/-- Installing an exec image introduces one freshly backed space and preserves the seal in every
surviving space, including inactive ones. -/
theorem sealed_installImage {k u : KernelData} (old : FilePagesSealed k)
    (layout : Loader.Layout) (exe : Loader.Executable) (input : Loader.Input)
    (choice : Loader.Choice) (file : Option FileId) (interpreter : Option Loader.Interpreter)
    (sid : AddressSpaceId) (fs : u.fileSystem = k.fileSystem)
    (store : u.backing = (layout.image exe input choice k.backing file interpreter).backing)
    (spaces : u.spaces = k.spaces.insert sid (layout.image exe input choice k.backing file interpreter).space) :
    FilePagesSealed u := by
  obtain ⟨cursor, _, above, below⟩ := LinuxLemmas.Layout.image_backing layout exe input choice k.backing file interpreter
  have found {id sp} (at_ : u.space? id = some sp) :
      (id = sid ∧ sp = (layout.image exe input choice k.backing file interpreter).space) ∨
        k.space? id = some sp := by
    simp only [KernelData.space?, spaces, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at at_ ⊢
    split at at_
    · rename_i same
      exact .inl ⟨(Std.LawfulEqCmp.eq_of_compare same).symm, (Option.some.inj at_).symm⟩
    · exact .inr at_
  constructor
  · intro p used
    rw [store]
    exact Nat.lt_of_lt_of_le (old.allocated p (fs ▸ used)) cursor
  · intro id space at_ page data bp atPage backing used
    rw [fs] at used
    rcases found at_ with ⟨_, rfl⟩ | was
    · exfalso
      apply Nat.not_le_of_lt (old.allocated bp used)
      apply above page bp
      rw [← Std.TreeMap.get?_eq_getElem?, atPage]; exact backing
    · exact old.covered id space was page data bp atPage backing used
  · intro id space at_ q d bp page back
    rw [store]
    rcases found at_ with ⟨_, rfl⟩ | was
    · exact image_stored layout exe input choice k.backing file interpreter page back
    · exact Nat.lt_of_lt_of_le (old.stored id space was q d bp page back) cursor
  · intro id space at_
    rcases found at_ with ⟨_, rfl⟩ | was
    · exact image_ordered layout exe input choice k.backing file interpreter
    · exact old.disjoint id space was
  · intro id space at_
    rcases found at_ with ⟨_, rfl⟩ | was
    · exact image_unshared layout exe input choice k.backing file interpreter
    · exact old.unshared id space was

end ProvableZdr.Gate.Proof.Quiet
