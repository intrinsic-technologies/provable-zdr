import ProvableZdr.Mallocng.AllocSlot.ExpansionEntry
import ProvableZdr.Mallocng.WFRelease

/-! Clamping the slot count and storing the active index at block 28. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs StepsLe word)

/-- The index stored after the signed minimum with the group's slot count. -/
def clampedIdx (last count : Nat) : Nat := min (last + 1) count - 1

def expandedByte (g : Meta) (count : Nat) : BitVec 8 :=
  (BitVec.ofNat 32 (clampedIdx g.lastIdx count) ||| (g.activeByte.setWidth 32 &&& 0xffffffe0)).setWidth 8

private theorem clampWord : ∀ last, last < 32 → ∀ n, n ≤ 201 → 0 < n →
    let slots := BitVec.ofNat 32 last + 1
    let cnt := BitVec.ofNat 32 n
    let f := cmpSpec slots cnt
    ((if !(f.ZF || (f.SF != f.OF)) then cnt else slots) - 1 &&& 31) =
      BitVec.ofNat 32 (clampedIdx last n) := by decide +kernel

private theorem lastWord (g : Meta) :
    (g.word.setWidth 8).setWidth 32 &&& 31 = BitVec.ofNat 32 g.lastIdx := by
  apply BitVec.eq_of_toNat_eq
  rw [GetMeta.lastIdx_bits, BitVec.toNat_ofNat]
  unfold Meta.lastIdx
  omega

/-- Both decoded fields of the stored byte. -/
theorem expandedByte_fields (g : Meta) (n : Nat) :
    (expandedByte g n).toNat % 32 = clampedIdx g.lastIdx n ∧
      (expandedByte g n).toNat / 32 = g.activeByte.toNat / 32 := by
  have bits : ∀ (old : BitVec 8), ∀ i, i < 32 →
      let b := (BitVec.ofNat 32 i ||| (old.setWidth 32 &&& 0xffffffe0)).setWidth 8
      b.toNat % 32 = i ∧ b.toNat / 32 = old.toNat / 32 := by decide +kernel
  apply bits
  have : g.lastIdx < 32 := Nat.mod_lt _ (by decide)
  unfold clampedIdx
  omega

theorem b28_expand {E H g} (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (n : Nat)
    (wf : HeapWF E H) (mem : HeapMem E m H) (member : g ∈ H.metas) (codeEq : E.code = code)
    (owner : word v 10 = g.addr) (group : word v 8 = g.group)
    (count : low32 v 6 = BitVec.ofNat 32 n) (pos : 0 < n) (hi : n ≤ 201) :
    ∃ w, (blk 28 Fn.alloc_slot.b28 v m s).blockStep image = .next
      (blk 8 Fn.alloc_slot.b8 w (memStore m (g.group + 8) (expandedByte g n)) s) ∧
      ∀ i (h : i < Reg.count), i ≠ 0 → i ≠ 2 → w[i] = v[i] := by
  have fw := mem.fields ⟨g.addr + 32, 1, g.word⟩ (HeapState.mem_fields_meta member (by
    simp [HeapState.metaFieldsOf]))
  obtain ⟨rWord, lWord⟩ : Readable m (g.addr + 32) 1 ∧ memLoad m (g.addr + 32) 8 = g.word.setWidth 8 := fw
  let f : Field := ⟨g.group + 8, 1, g.activeByte.setWidth 64⟩
  have hf : f ∈ HeapState.groupFieldsOf g := by simp [f, HeapState.groupFieldsOf]
  obtain ⟨rByte, val⟩ := mem.fields f (HeapState.mem_fields_group member hf)
  have lByte : memLoad m (g.group + 8) 8 = g.activeByte := by simpa [f] using val
  have zone : f ∈ H.groupZoneFields := List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨g, member, hf⟩))
  obtain ⟨r, hr, ⟨o, kind⟩, lo, high⟩ := wf.groupZone f zone
  have wr := (mem.rw r hr (by rw [kind]; rfl)).2.sub lo high
  change Writable E.code m (g.group + 8) 1 at wr
  rw [codeEq] at wr
  change Writable image.code m (g.group + 8) 1 at wr
  change Readable m (g.group + 8) 1 at rByte
  change Value.get 64 v[10] = _ at owner
  change Value.get 64 v[8] = _ at group
  change (Value.get 64 v[6]).setWidth 32 = _ at count
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b28_eval]
  simp only [owner, group, rWord, rByte, wr, lWord, lByte, count, lastWord,
    clampWord g.lastIdx (wf.metaOk g member).1 n hi pos, ↓reduceIte]
  refine ⟨?_, ?step, ?keep⟩
  case step => alloc_slot_jump
  case keep => alloc_slot_regs

/-- Expanding to any larger valid active index keeps the masks well formed. The first
newly active slot was inactive at entry, so the common activation path has a nonzero mask. -/
theorem expand_masks {g : Meta} (ok : g.MasksOk) (b : BitVec 8)
    (grows : g.activeIdx < b.toNat % 32) (fits : b.toNat % 32 ≤ g.lastIdx) :
    let y := {g with activeByte := b}
    y.MasksOk ∧ y.freed &&& actMask y ≠ 0 := by
  let y := {g with activeByte := b}
  have newIdx : y.activeIdx = b.toNat % 32 := rfl
  have inside := ok.availActive
  unfold Meta.activeMask at inside
  rw [Nat.and_two_pow_sub_one_eq_mod] at inside
  have lt : g.avail.toNat < 2 ^ (g.activeIdx + 1) :=
    inside ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
  refine ⟨⟨ok.disjoint, ok.availIn, ok.freedIn, ?_, ?_, fits, ?_⟩, ?_⟩
  · change g.avail.toNat &&& (2 ^ (y.activeIdx + 1) - 1) = g.avail.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (by omega)))
  · intro i inactive last
    exact ok.inactiveFreed i (by change b.toNat % 32 < i at inactive; omega) last
  · intro zero
    have old := ok.classZeroFull zero
    omega
  · intro empty
    have bit := congrArg (fun m : BitVec 32 => m.getLsbD (g.activeIdx + 1)) empty
    change (g.freed &&& actMask y).getLsbD (g.activeIdx + 1) = _ at bit
    rw [BitVec.getLsbD_and, ok.inactiveFreed _ (by omega) (by omega),
      actMask_getLsbD, decide_eq_true (show g.activeIdx + 1 ≤ y.activeIdx by omega)] at bit
    simp at bit

/-- Registers preserved from the table loads through the active-byte store. -/
def ExpandGroupKeeps (v w : Regs) : Prop :=
  ∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 9 →
    i ≠ 19 → i ≠ 20 → i ≠ 21 → w[i] = v[i]

/-- A singleton on the partial-activation path reaches the common mask-activation block.
The only memory change is the active-index byte, which grows strictly within the slot count. -/
theorem partial_group_run {E H g} (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (wf : HeapWF E H) (mem : HeapMem E m H) (member : g ∈ H.metas) (cls : g.sc < 48)
    (codeEq : E.code = code) (incomplete : g.activeIdx < g.lastIdx)
    (owner : word v 10 = g.addr) (group : word v 8 = g.group)
    (index : word v 9 = BitVec.ofNat 64 g.activeIdx) :
    ∃ w j, j ≤ 168 ∧
      StepsLe image 4120 (blk 25 Fn.alloc_slot.b25 v m s)
        (blk 8 Fn.alloc_slot.b8 w (memStore m (g.group + 8) (expandedByte g (g.activeIdx + 2 + j))) s) ∧
      g.activeIdx < clampedIdx g.lastIdx (g.activeIdx + 2 + j) ∧
      clampedIdx g.lastIdx (g.activeIdx + 2 + j) ≤ g.lastIdx ∧
      (let y := {g with activeByte := expandedByte g (g.activeIdx + 2 + j)}
       y.MasksOk ∧ y.freed &&& actMask y ≠ 0) ∧
      ExpandGroupKeeps v w := by
  obtain ⟨a, entry, span, count, stride, ka⟩ := b25_expand v m s mem member cls owner index
  have facts := wf.metaOk g member
  have last := facts.1
  obtain ⟨b, j, hj, loop, cb, _, kb⟩ := expansion_run facts.2.2.2.1 cls last incomplete
    a m s span count stride
  have during (i : Nat) (hi : i < Reg.count) (h0 : i ≠ 0) (h1 : i ≠ 1) (h2 : i ≠ 2)
      (h6 : i ≠ 6) (h9 : i ≠ 9) (h19 : i ≠ 19) (h20 : i ≠ 20) (h21 : i ≠ 21) :
      b[i] = v[i] := (kb i hi h0 h1 h2 h6 h19 h20 h21).trans (ka i hi h0 h2 h6 h9)
  have kept8 : b[8] = v[8] := during 8 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have kept10 : b[10] = v[10] := during 10 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨w, store, kw⟩ := b28_expand b m s _ wf mem member codeEq
    ((congrArg (Value.get 64) kept10).trans owner) ((congrArg (Value.get 64) kept8).trans group)
    cb (by omega) (by omega)
  have byte := (expandedByte_fields g (g.activeIdx + 2 + j)).1
  have grows : g.activeIdx < clampedIdx g.lastIdx (g.activeIdx + 2 + j) := by unfold clampedIdx; omega
  have fits : clampedIdx g.lastIdx (g.activeIdx + 2 + j) ≤ g.lastIdx := by unfold clampedIdx; omega
  exact ⟨w, j, hj, (((StepsLe.blockAt (n := 32) func_alloc_slot entry (by decide)).trans loop).trans
    (StepsLe.blockAt (n := 32) func_alloc_slot store (by decide))).mono (by decide),
    grows, fits, expand_masks facts.2.2.2.1 _ (byte ▸ grows) (byte ▸ fits),
    fun i hi h0 h1 h2 h6 h9 h19 h20 h21 =>
      (kw i hi h0 h2).trans (during i hi h0 h1 h2 h6 h9 h19 h20 h21)⟩

end ProvableZdr.Mallocng.AllocSlot
