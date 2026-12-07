import ProvableZdr.Mallocng.AllocSlot.UserSlot

/-! The unsigned offset reduction used by both copies of enframe. -/

namespace ProvableZdr.Mallocng.AllocSlot

/-- The three shift-and-OR instructions used when the byte exceeds the slack. -/
def slackMask (slack : Nat) : Nat :=
  let m := slack ||| slack >>> 1
  let m := m ||| m >>> 2
  m ||| m >>> 4

/-- enframe starts with an eight-bit offset. If it exceeds the available space,
the three shifts and at most one subtraction select the final offset. -/
def cycleOffset (raw slack : Nat) : Nat :=
  let off := raw % 256
  if off ≤ slack then off else
    let reduced := off &&& slackMask slack
    if reduced ≤ slack then reduced else reduced - (slack + 1)

/-- The final assertion succeeds. The chosen offset still fits in one byte. -/
theorem cycleOffset_bounds (raw slack : Nat) :
    cycleOffset raw slack ≤ slack ∧ cycleOffset raw slack < 256 := by
  have byte : raw % 256 < 256 := Nat.mod_lt _ (by decide)
  unfold cycleOffset
  dsimp only
  split
  · rename_i h; exact ⟨h, byte⟩
  · rename_i large
    have maskBound : ∀ s, s < 256 → slackMask s ≤ 2 * s + 1 := by decide +kernel
    have a := Nat.and_le_left (n := raw % 256) (m := slackMask slack)
    have b := Nat.and_le_right (n := raw % 256) (m := slackMask slack)
    have upper := maskBound slack (by omega)
    split <;> omega

/-- With the actual quotient used as slack, the requested bytes and trailer
fit after shifting the returned pointer forward. -/
theorem cycleOffset_fits (raw stride n : Nat) (fits : n + 4 ≤ stride) :
    16 * cycleOffset raw ((stride - 4 - n) / 16) + n + 4 ≤ stride := by
  have bound := (cycleOffset_bounds raw ((stride - 4 - n) / 16)).1
  omega

/-- Geometry at the actual cycling offset for a regular class-stride slot. -/
theorem class_enframe_geom {E H g} (wf : HeapWF E H) (hg : g ∈ H.metas)
    {i n : Nat} (raw : Nat) (cls : g.sc < 48) (idx : i ≤ g.lastIdx)
    (avail : g.avail.getLsbD i = false) (freed : g.freed.getLsbD i = false)
    (stride : g.stride = 16 * sizeClass g.sc) (units : sizeClass g.sc * (g.lastIdx + 1) ≤ 65536)
    (fits : n + 4 ≤ g.stride) :
    let off := cycleOffset raw ((g.stride - 4 - n) / 16)
    SlotGeom g (userSlot g i (sizeClass g.sc * i + off) n) :=
  class_user_slot wf hg cls idx avail freed stride units (cycleOffset_fits raw _ n fits)

/-- For an individually mapped large allocation the page count fixes the
stride, including the allowance for both its header and trailer. -/
theorem dedicated_enframe_geom {E H g} (wf : HeapWF E H) (hg : g ∈ H.metas)
    {n : Nat} (raw : Nat) (cls : g.sc = 63) (one : g.lastIdx = 0)
    (pages : g.maplen = (n + 20 + 4095) / 4096)
    (avail : g.avail.getLsbD 0 = false) (freed : g.freed.getLsbD 0 = false) :
    let off := cycleOffset raw ((g.stride - 4 - n) / 16)
    SlotGeom g (userSlot g 0 off n) := by
  have nonzero : g.maplen ≠ 0 := by omega
  have fits : n + 4 ≤ g.stride := by rw [Meta.stride, ite_eq_left ⟨one, nonzero⟩]; omega
  exact dedicated_user_slot wf hg cls one pages avail freed (cycleOffset_bounds raw _).2
    (cycleOffset_fits raw _ n fits)

end ProvableZdr.Mallocng.AllocSlot
