import LinuxUserProofs.VM.LoadStack
import LinuxUserProofs.VM.LoadArgs

/-!
# A layout image and the backing store it starts from (lean-x86)

The model's `Layout.image` maps the stack, the executable's segments and then, when the loader opened
one, the interpreter's segments (`execve` builds `layout.image … (some file) interpreter`). The
gate's image proofs need, for every interpreter, four facts about the backing store `orig` an image
starts from (`ImageBacking`): the allocation cursor only grows, the bytes of pages below the old
cursor are kept, and every page the image maps is backed at or above the old cursor and below the
new one. `Layout.image_backing` proves them from upstream's lemmas for one `mapFresh` and one
`mapSegment` of any executable.
-/

namespace ProvableZdr.Gate.LinuxLemmas
open LinuxUser LinuxUserProofs.VM

/-- What an image built over the backing store `orig` does to it: the cursor only grows, the pages
below the old cursor read as before, and every mapped page is backed at or above the old cursor
and below the new one. -/
abbrev ImageBacking (orig : BackingStore) (img : Loader.Image) : Prop :=
  orig.nextPage ≤ img.backing.nextPage ∧
    (∀ (pb off : Nat), pb < orig.nextPage → off < BackingStore.pageSize →
      img.backing.read pb off = orig.read pb off) ∧
    (∀ (q p : Nat), (img.space.pages[q]?).bind AddressSpace.Page.backing = some p → orig.nextPage ≤ p) ∧
    (∀ (q p : Nat), (img.space.pages[q]?).bind AddressSpace.Page.backing = some p → p < img.backing.nextPage)

theorem ImageBacking.empty (backing : BackingStore) :
    ImageBacking backing ({ backing } : Loader.Image) :=
  ⟨Nat.le_refl _, fun _ _ _ _ => rfl, fun _ _ hit => by simp at hit, fun _ _ hit => by simp at hit⟩

theorem ImageBacking.mapFresh {orig : BackingStore} {img : Loader.Image} (h : ImageBacking orig img)
    (start pages : Nat) (permissions : AddressSpace.Permissions) (runs : List (Nat × List UInt8))
    (kind : AddressSpace.BackingKind) (growsDown : Bool) :
    ImageBacking orig (Loader.mapFresh img start pages permissions runs kind growsDown) := by
  obtain ⟨cursor, read, above, below⟩ := h
  refine ⟨?_, ?_, ?_, mapFresh_backing_allocated img start pages permissions runs kind growsDown below⟩
  · rw [mapFresh_nextPage]
    exact Nat.le_trans cursor (Nat.le_add_right _ _)
  · intro pb off low bound
    rw [read_mapFresh_below img start pages permissions runs kind growsDown pb off bound
      (Nat.lt_of_lt_of_le low cursor)]
    exact read pb off low bound
  · intro q p hit
    by_cases old : p < img.backing.nextPage
    · exact above q p (mapFresh_low_backing img start pages permissions runs kind growsDown q p old hit)
    · exact Nat.le_trans cursor (Nat.not_lt.mp old)

theorem ImageBacking.mapSegment {orig : BackingStore} {img : Loader.Image} (h : ImageBacking orig img)
    (exe : Loader.Executable) (seg : Loader.LoadSegment) :
    ImageBacking orig (Loader.mapSegment exe img seg) := by
  obtain ⟨cursor, read, above, below⟩ := h
  refine ⟨Nat.le_trans cursor (mapSegment_nextPage_le exe img seg), ?_, ?_,
    mapSegment_backing_allocated exe img seg below⟩
  · intro pb off low bound
    rw [read_mapSegment_below exe img seg pb off bound (Nat.lt_of_lt_of_le low cursor)]
    exact read pb off low bound
  · intro q p hit
    by_cases old : p < img.backing.nextPage
    · exact above q p (mapSegment_low_backing exe img seg q p old hit)
    · exact Nat.le_trans cursor (Nat.not_lt.mp old)

theorem ImageBacking.foldl {orig : BackingStore} (exe : Loader.Executable)
    (f : Loader.LoadSegment → Loader.LoadSegment) (segs : List Loader.LoadSegment) {img : Loader.Image}
    (h : ImageBacking orig img) :
    ImageBacking orig (segs.foldl (fun s seg => Loader.mapSegment exe s (f seg)) img) := by
  induction segs generalizing img with
  | nil => exact h
  | cons seg rest ih => exact ih (ImageBacking.mapSegment h exe (f seg))

/-- A layout image, with or without an interpreter, over the backing store it starts from. -/
theorem Layout.image_backing (l : Loader.Layout) (exe : Loader.Executable) (input : Loader.Input)
    (choice : Loader.Choice) (backing : BackingStore) (file : Option FileId)
    (interpreter : Option Loader.Interpreter) :
    ImageBacking backing (l.image exe input choice backing file interpreter) := by
  unfold Loader.Layout.image
  dsimp only
  cases interpreter with
  | none => exact ImageBacking.foldl exe _ exe.loads (ImageBacking.mapFresh (ImageBacking.empty backing) ..)
  | some i =>
    exact ImageBacking.foldl i.elf _ i.elf.loads
      (ImageBacking.foldl exe _ exe.loads (ImageBacking.mapFresh (ImageBacking.empty backing) ..))

end ProvableZdr.Gate.LinuxLemmas
