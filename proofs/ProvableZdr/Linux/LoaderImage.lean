import LinuxUserPrelude
import LinuxUserProofs.Lift.Eval
import LinuxUserProofs.Memory
import LinuxUserProofs.VM.CallSteps
import LinuxUserProofs.VM.Decisions
import LinuxUserProofs.VM.Launch
import LinuxUserProofs.VM.LoadArgs
import LinuxUserProofs.VM.LoadChunks
import ProvableZdr.Spec.Basic
import X86Proofs.Lift.Generated.Values
import X86Proofs.VM.Frame

/-!
# The loader's image: its address space, its stack, the placed strings

For the state `Loader.build` makes and the image `Loader.image` it holds:

- `build_currentSpace`, `build_space?_eq`: the current address space is the image's, and it is the
  only one.
- `image_location_injective`: in the image, distinct addresses resolve to distinct backing cells.
- `image_stack_rw`: a stack address of the image is mapped readable and writable.
- `image_gap_unmapped`: nothing is mapped below the stack and above every segment's end.
- `mappingAt?_congr`: a mapping reads only the pages and the regions.
- `placed_bounds`: a string placed down lies between the low end and the top.
-/

namespace ProvableZdr.Linux

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM

section Image

variable (program : Loader.Executable) (input : Loader.Input) (launch : Loader.Launch)
  (choice : Loader.Choice)

/-- In the loader's image, distinct addresses resolve to distinct cells: no two pages share a
backing page (`image_page_backing_injective`), and a cell is a backing page and an offset. -/
theorem image_location_injective {x y : Nat} {cell : BackingStore.PageId × Nat}
    (hx : Memory.location (Loader.image program input launch choice none).space x = some cell)
    (hy : Memory.location (Loader.image program input launch choice none).space y = some cell) :
    x = y := by
  rw [location_eq_backingPage] at hx hy
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨q, hq, heq⟩ := Option.map_eq_some_iff.mp hy
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, hmod⟩ := heq
  obtain ⟨d1, h1, hb1⟩ := backingPage_page hp
  obtain ⟨d2, h2, hb2⟩ := backingPage_page hq
  rw [Std.TreeMap.get?_eq_getElem?] at h1 h2
  have hP := image_page_backing_injective program input launch choice _ _ q
    (by rw [h1]; exact hb1) (by rw [h2]; exact hb2)
  simp only [BackingStore.pageSize] at hP hmod
  omega

/-- The state the loader builds: its current address space is the image's. -/
theorem build_currentSpace (tid : Tid) :
    (Loader.build Machine.Profile.platform program input launch choice tid none).external.currentSpace? =
      some (Loader.image program input launch choice none).space := by
  obtain ⟨task, htask, _, hspace, _⟩ := build_task program input launch choice tid none
  simp only [KernelData.currentSpace?, KernelData.currentTask?, build_current, Option.bind_some,
    htask, hspace, build_space]

private theorem spaceId_compare (a b : AddressSpaceId) :
    compare a b = compare a.val b.val := by
  cases a; cases b
  simp [compare, instOrdAddressSpaceId.ord]

local instance : Std.TransCmp (compare : AddressSpaceId → AddressSpaceId → Ordering) where
  eq_swap {a b} := by
    rw [spaceId_compare, spaceId_compare]
    exact Std.OrientedCmp.eq_swap
  isLE_trans {a b c} := by
    rw [spaceId_compare, spaceId_compare, spaceId_compare]
    exact Std.TransCmp.isLE_trans

/-- The state the loader builds: its only address space is the image's. -/
theorem build_space?_eq (tid : Tid) {sid : AddressSpaceId} {sp : AddressSpace}
    (h : (Loader.build Machine.Profile.platform program input launch choice tid none).external.space? sid =
      some sp) : sp = (Loader.image program input launch choice none).space := by
  change ((∅ : Std.TreeMap AddressSpaceId AddressSpace compare).insert ⟨0⟩
    (Loader.image program input launch choice none).space).get? sid = some sp at h
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at h
  split at h
  · exact (Option.some.inj h).symm
  · simp at h

/-- A stack address of the image is mapped readable and writable. -/
theorem image_stack_rw (hpossible : choice.Possible program)
    (hfail : Loader.failure program input launch choice none = none) (a : Nat)
    (hlo : (Loader.layout program input launch choice).bottom ≤ a)
    (hhi : a < (Loader.layout program input launch choice).top) :
    ∃ m, (Loader.image program input launch choice none).space.mappingAt? a = some m ∧
      m.pagePermissions.read = true ∧ m.pagePermissions.write = true := by
  have hb := layout_bottom_mod program input launch choice hpossible
  have ht := layout_top_mod program input launch choice hpossible
  have hp := pageHeld_image_stack program input launch choice hpossible hfail
    (a / BackingStore.pageSize)
    (by simp only [Loader.pageSize, BackingStore.pageSize] at *; omega)
    (by simp only [Loader.pageSize, BackingStore.pageSize] at *; omega)
  obtain ⟨hown, hplo, hphi, data, bp, hget, hback, _⟩ := hp
  refine ⟨_, mapping?_of_owns hown hplo hphi hget, ?_, ?_⟩ <;>
    simp only [AddressSpace.Region.mapping, stackRegion, AddressSpace.Mapping.pagePermissions,
      hback, AddressSpace.BackingKind.advance]

/-- Below the stack and above every segment's end, nothing is mapped. -/
theorem image_gap_unmapped (hpossible : choice.Possible program)
    (hfail : Loader.failure program input launch choice none = none) (B : Nat)
    (hbss : ∀ segment ∈ program.loads,
      (segment.shift (Loader.bias program choice)).bssEnd ≤ B) (a : Nat)
    (hB : B + 4096 ≤ a) (ha : a < (Loader.layout program input launch choice).bottom) :
    (Loader.image program input launch choice none).space.mappingAt? a = none := by
  have hb := layout_bottom_mod program input launch choice hpossible
  have hg := image_gap_pages program input launch choice hfail (a / BackingStore.pageSize)
    (fun segment hs => Nat.le_trans (hbss segment hs)
      (by simp only [Loader.pageSize, BackingStore.pageSize] at *; omega))
    (by simp only [Loader.pageSize, BackingStore.pageSize] at *; omega)
  simp [AddressSpace.mappingAt?, AddressSpace.mapping?, hg]


/-- A mapping reads only the pages and the regions. -/
theorem mappingAt?_congr {s t : AddressSpace} (hp : s.pages = t.pages)
    (hr : s.regions = t.regions) (a : Nat) : s.mappingAt? a = t.mappingAt? a := by
  simp only [AddressSpace.mappingAt?, AddressSpace.mapping?, AddressSpace.region?, hp, hr]

end Image

/-- A string placed down lies between the low end and `top` (LoadArgs.lean's private
`placed_string_bounds`). -/
theorem placed_bounds (top : Nat) (strings : List (List UInt8))
    (positive : 0 < (Loader.placeDown top strings).2) (index : Nat) (inside : index < strings.length) :
    (Loader.placeDown top strings).2 ≤ (Loader.placeDown top strings).1.getD index 0 ∧
      (Loader.placeDown top strings).1.getD index 0 + (strings.getD index []).length + 1 ≤ top := by
  induction strings generalizing index with
  | nil => simp at inside
  | cons bytes later ih =>
    have eq : (Loader.placeDown top (bytes :: later)).2 =
        (Loader.placeDown top later).2 - (bytes.length + 1) := rfl
    have endEq : (Loader.placeDown top (bytes :: later)).2 + bytes.length + 1 =
        (Loader.placeDown top later).2 := by
      rw [eq] at positive ⊢; omega
    cases index with
    | zero =>
      change (Loader.placeDown top (bytes :: later)).2 ≤ (Loader.placeDown top (bytes :: later)).2 ∧
        (Loader.placeDown top (bytes :: later)).2 + bytes.length + 1 ≤ top
      exact ⟨Nat.le_refl _, by rw [endEq]; exact placeDown_low_le top later⟩
    | succ index =>
      obtain ⟨lo, hi⟩ := ih (by rw [eq] at positive; omega) index (by simpa using inside)
      change (Loader.placeDown top (bytes :: later)).2 ≤ (Loader.placeDown top later).1.getD index 0 ∧ _
      exact ⟨by rw [eq]; omega, hi⟩

/-! ## The code's addresses -/

end ProvableZdr.Linux
