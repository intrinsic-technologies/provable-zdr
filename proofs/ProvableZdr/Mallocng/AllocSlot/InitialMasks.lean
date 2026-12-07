import ProvableZdr.Mallocng.AllocSlot.Expansion
import ProvableZdr.Mallocng.WFRelease

/-! The masks stored when a new group is constructed, before slot zero is taken. -/

namespace ProvableZdr.Mallocng.AllocSlot

/-- The five-bit last index, freeable bit, six-bit class and page count occupy
all 64 bits of the initialized meta word. -/
def groupWord (sc last pages : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (pages * 4096 + sc * 64 + 32 + last)

theorem groupWord_fields (sc last pages : Nat) (cls : sc < 64) (idx : last < 32)
    (bounded : pages < 2 ^ 52) :
    let word := groupWord sc last pages
    word.toNat % 32 = last ∧ word.toNat / 32 % 2 = 1 ∧
      word.toNat / 64 % 64 = sc ∧ word.toNat / 4096 = pages := by
  simp only [groupWord, BitVec.toNat_ofNat]
  omega

private theorem initialBits : ∀ last : Nat, last < 32 → ∀ active : Nat, active ≤ last →
    let all := (2 : BitVec 32) <<< last - 1
    let avail := (2 : BitVec 32) <<< active - 1
    let freed := all - avail
    avail &&& freed = 0 ∧ avail.toNat &&& (2 ^ (last + 1) - 1) = avail.toNat ∧
    freed.toNat &&& (2 ^ (last + 1) - 1) = freed.toNat ∧
    avail.toNat &&& (2 ^ (active + 1) - 1) = avail.toNat ∧
    ∀ i, i ≤ last → active < i → freed.getLsbD i = true := by
  set_option maxRecDepth 8192 in decide +kernel

/-- The nested path stores `count - 1` as the active index. The mapped path is
reachable only beyond half a page. The class-zero count makes that impossible. -/
theorem initial_masks {g : Meta} (usage : Nat) (activeLe : g.activeIdx ≤ g.lastIdx)
    (a : g.avail = actMask g) (f : g.freed = allMask32 g - actMask g)
    (created : g.activeIdx = g.lastIdx ∨ 2048 < 16 * (sizeClass g.sc * groupCount g.sc usage) + 16) :
    g.MasksOk := by
  have bits := initialBits g.lastIdx (Nat.mod_lt _ (by decide)) g.activeIdx activeLe
  refine ⟨?_, ?_, ?_, ?_, ?_, activeLe, ?_⟩
  · rw [a, f]; exact bits.1
  · rw [a]; exact bits.2.1
  · rw [f]; exact bits.2.2.1
  · rw [a]; exact bits.2.2.2.1
  · intro i lo hi
    rw [f]; exact bits.2.2.2.2 i hi lo
  · intro cls
    rcases created with full | mapped
    · exact full
    · rw [cls, classZeroCount] at mapped
      exact False.elim ((by decide : ¬ 2048 < 16 * (sizeClass 0 * 30) + 16) mapped)

/-- After issuing the metadata, the links start at zero. Updating the five-bit
active index retains the three untouched bits of the group-header byte. -/
def newGroup (addr base : BitVec 64) (sc last active pages : Nat) (oldByte : BitVec 8) : Meta :=
  let avail := (2 : BitVec 32) <<< active - 1
  let all := (2 : BitVec 32) <<< last - 1
  ⟨addr, 0, 0, base, avail, all - avail, groupWord sc last pages,
    BitVec.ofNat 8 (32 * (oldByte.toNat / 32) + active)⟩

theorem newGroup_fields (addr base : BitVec 64) {sc last active pages : Nat} (oldByte : BitVec 8)
    (cls : sc < 64) (idx : last < 32) (le : active ≤ last) (bounded : pages < 2 ^ 52) :
    let g := newGroup addr base sc last active pages oldByte
    g.sc = sc ∧ g.lastIdx = last ∧ g.activeIdx = active ∧ g.freeable = true ∧ g.maplen = pages := by
  have fields := groupWord_fields sc last pages cls idx bounded
  have old := oldByte.isLt
  change (groupWord sc last pages).toNat / 64 % 64 = sc ∧
    (groupWord sc last pages).toNat % 32 = last ∧
    (32 * (oldByte.toNat / 32) + active) % 256 % 32 = active ∧
    ((groupWord sc last pages).toNat / 32 % 2 == 1) = true ∧ (groupWord sc last pages).toNat / 4096 = pages
  exact ⟨fields.2.2.1, fields.1, by omega, beq_iff_eq.mpr fields.2.1, fields.2.2.2⟩

/-- Both creation paths establish all the mask invariants before allocating
slot zero. Only the nested path can create a class-zero group. -/
theorem newGroup_masks (addr base : BitVec 64) {sc last active pages : Nat} (oldByte : BitVec 8)
    (usage : Nat) (cls : sc < 48) (idx : last < 32) (le : active ≤ last) (bounded : pages < 2 ^ 52)
    (branch : active = last ∨ 2048 < 16 * (sizeClass sc * groupCount sc usage) + 16) :
    (newGroup addr base sc last active pages oldByte).MasksOk := by
  let g := newGroup addr base sc last active pages oldByte
  obtain ⟨scEq, lastEq, actEq, _, _⟩ := newGroup_fields addr base oldByte (by omega : sc < 64) idx le bounded
  apply initial_masks (g := g) usage
  · simpa only [g, actEq, lastEq] using le
  · change _ = (2 : BitVec 32) <<< g.activeIdx - 1
    rw [show g.activeIdx = active from actEq]; rfl
  · change _ = ((2 : BitVec 32) <<< g.lastIdx - 1) - ((2 : BitVec 32) <<< g.activeIdx - 1)
    rw [show g.lastIdx = last from lastEq, show g.activeIdx = active from actEq]; rfl
  · simpa only [g, actEq, lastEq, scEq] using branch

end ProvableZdr.Mallocng.AllocSlot
