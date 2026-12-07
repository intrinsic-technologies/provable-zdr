import ProvableZdr.Mallocng.AllocSlot.Common
import ProvableZdr.Mallocng.AllocSlot.GroupSize
import ProvableZdr.Mallocng.AllocSlot.Tables
import ProvableZdr.Llama2c.Img.Evals186
import ProvableZdr.Llama2c.Img.Evals187

/-! The parent-class computation before the recursive call of `alloc_slot` (blocks 98–100).
R9 holds the total slot bytes, RSI receives the request and EDI receives the parent class. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word)

set_option maxRecDepth 8192

/-- The size comparison selects the de Bruijn path for every nested size of at least 10
units. RSI receives the exact parent request, and the class calculation starts in RDI. -/
theorem b98_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (u : Nat) (lo : 10 ≤ u) (hi : u < 128) (size : word v 9 = BitVec.ofNat 64 (16 * u)) :
    ∃ v', (blk 98 Fn.alloc_slot.b98 v m s).blockStep image =
        .next (blk 99 Fn.alloc_slot.b99 v' m s) ∧
      word v' 6 = BitVec.ofNat 64 (16 * u + 12) ∧ word v' 7 = BitVec.ofNat 64 u ∧
      ∀ i (h : i < Reg.count), i ≠ 6 → i ≠ 7 → i ≠ 16 → i ≠ 19 → v'[i] = v[i] := by
  have small : ∀ n, n < 128 → 10 ≤ n →
      let x := BitVec.ofNat 64 (16 * n)
      ((cmpSpec x 144).CF || (cmpSpec x 144).ZF) = false ∧
        x + 12 = BitVec.ofNat 64 (16 * n + 12) ∧ x >>> 4 = BitVec.ofNat 64 n := by
    decide +kernel
  obtain ⟨hb, hr, hu⟩ := small u hi lo
  change Value.get 64 v[9] = _ at size
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b98_eval]
  simp only [size, hb, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?req, ?units, ?regs⟩
  case step => alloc_slot_jump
  case req => exact hr
  case units => exact hu
  case regs => alloc_slot_regs

/-- The single bit isolating the highest bit of `u + 1` in block 99. -/
private def highBit (x : BitVec 64) : BitVec 64 :=
  let n := (x + 1).setWidth 32
  let a := n >>> 2 ||| n >>> 1
  let b := a ||| a >>> 2
  let c := b ||| b >>> 4
  (~~~c &&& (c.setWidth 64 + 1).setWidth 32).setWidth 64

theorem b99_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (u : Nat) (hi : u < 128) (units : word v 7 = BitVec.ofNat 64 u) :
    ∃ v', (blk 99 Fn.alloc_slot.b99 v m s).blockStep image =
        .next (blk 100 Fn.alloc_slot.b100 v' m s) ∧
      word v' 0 = BitVec.ofNat 64 (2 ^ (u + 1).log2) ∧ word v' 1 = BitVec.ofNat 64 (u + 1) ∧
      ∀ i (h : i < Reg.count), i ≠ 0 → i ≠ 1 → i ≠ 7 → v'[i] = v[i] := by
  have bits : ∀ n, n < 128 →
      highBit (BitVec.ofNat 64 n) = BitVec.ofNat 64 (2 ^ (n + 1).log2) ∧
        BitVec.ofNat 64 n + 1 = BitVec.ofNat 64 (n + 1) := by decide +kernel
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b99_eval]
  refine ⟨?_, ?step, ?bit, ?sum, ?regs⟩
  case step => alloc_slot_jump
  case bit =>
    change highBit (word v 7) = _
    exact units ▸ (bits u hi).1
  case sum =>
    change word v 7 + 1 = _
    exact units ▸ (bits u hi).2
  case regs => alloc_slot_regs

private theorem debruijn_rip :
    place_alloc_slot.pc Fn.alloc_slot.code 427 + 7 +
      BitVec.signExtend 64 (place_alloc_slot.rel32 Fn.alloc_slot.code 11) = debruijnAddr := by
  decide +kernel

/-- Byte selected from the de Bruijn table in block 100. -/
private def hashIndex (u : Nat) : BitVec 64 :=
  (((BitVec.ofNat 64 (2 ^ (u + 1).log2)).setWidth 32 * 124511785) >>> 27).setWidth 64

private def baseIndex (u : Nat) : Nat := 4 * (u + 1).log2 - 4

private def secondIndex (u : Nat) : Nat :=
  let b := baseIndex u
  if sizeClass (b + 1) < u + 1 then b + 2 else b

/-- The 32-bit base index after the signed byte load and LEA at 0x407397. -/
private def base32 (byte : BitVec 8) : BitVec 32 :=
  (((byte.signExtend 32).setWidth 64 <<< 2) - 4).setWidth 32

private def second32 (u : Nat) : BitVec 32 :=
  let byte := BitVec.ofNat 8 (debruijn32.getD (hashIndex u).toNat 0)
  let b := base32 byte
  let a := (BitVec.ofNat 16 (sizeClass (baseIndex u + 1))).setWidth 64
  if (cmpSpec a (BitVec.ofNat 64 (u + 1))).CF then (b.setWidth 64 + 2).setWidth 32 else b

private theorem indices : ∀ u, u < 128 → 10 ≤ u →
    let byte := BitVec.ofNat 8 (debruijn32.getD (hashIndex u).toNat 0)
    let w := second32 u
    let c := (BitVec.ofNat 16 (sizeClass (secondIndex u))).setWidth 64
    (hashIndex u).toNat < 32 ∧ baseIndex u + 1 < 48 ∧ secondIndex u < 48 ∧
    cbwSpec 64 ((base32 byte |>.setWidth 64) + 1 |>.setWidth 32) <<< 1 =
      BitVec.ofNat 64 (2 * (baseIndex u + 1)) ∧
    w.signExtend 64 <<< 1 = BitVec.ofNat 64 (2 * secondIndex u) ∧
    (w + BitVec.ofNat 32 (cmpSpec c (BitVec.ofNat 64 (u + 1))).CF.toNat).setWidth 64 =
      BitVec.ofNat 64 (parentClass u) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
/-- The byte and both words in the class search are readable heap table entries.
The search delivers the class to EDI, preserving RSI for the recursive call. -/
theorem b100_step {E H} (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (u : Nat) (lo : 10 ≤ u) (hi : u < 128) (mem : HeapMem E m H)
    (bit : word v 0 = BitVec.ofNat 64 (2 ^ (u + 1).log2))
    (n : word v 1 = BitVec.ofNat 64 (u + 1)) (table : word v 8 = sizeClassesAddr) :
    ∃ v', (blk 100 Fn.alloc_slot.b100 v m s).blockStep image =
        .next (blk 101 Fn.alloc_slot.b101 v' m s) ∧
      word v' 7 = BitVec.ofNat 64 (parentClass u) ∧
      ∀ i (h : i < Reg.count), i ≠ 0 → i ≠ 7 → i ≠ 9 → v'[i] = v[i] := by
  obtain ⟨hd, hb, hs, addr1, addr2, result⟩ := indices u hi lo
  obtain ⟨rd, ld⟩ := debruijn_load mem _ hd
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at rd ld
  obtain ⟨r1, l1⟩ := class_load mem _ hb
  obtain ⟨r2, l2⟩ := class_load mem _ hs
  rw [← addr1] at r1 l1
  rw [← addr2] at r2 l2
  change Value.get 64 v[0] = _ at bit
  change Value.get 64 v[1] = _ at n
  change Value.get 64 v[8] = _ at table
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b100_eval]
  simp only [debruijn_rip, bit, n, table]
  unfold hashIndex at rd ld
  unfold base32 hashIndex at r1 l1
  simp only [second32, base32, hashIndex] at r2 l2
  simp only [rd, ld, r1, l1, r2, l2, ↓reduceIte]
  refine ⟨?_, ?step, ?index, ?regs⟩
  case step => alloc_slot_jump
  case index => exact result
  case regs => alloc_slot_regs

/-- From the half-page arm of `alloc_group` to the recursive call instruction's block.
The computed request fits the enclosing size class, and the callee has a smaller frame bound. -/
theorem nested_class_path {E H} (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (sc usage : Nat) (hsc : sc < 48) (mem : HeapMem E m H) (table : word v 8 = sizeClassesAddr)
    (size : word v 9 = BitVec.ofNat 64 (16 * (sizeClass sc * groupCount sc usage)))
    (nested : 16 * (sizeClass sc * groupCount sc usage) + 16 ≤ 2048) :
    let units := sizeClass sc * groupCount sc usage
    let parent := parentClass units
    ∃ v', ProvableZdr.Llama2c.StepsLe image 60 (blk 98 Fn.alloc_slot.b98 v m s)
        (blk 101 Fn.alloc_slot.b101 v' m s) ∧
      word v' 7 = BitVec.ofNat 64 parent ∧ word v' 6 = BitVec.ofNat 64 (16 * units + 12) ∧
      sc < parent ∧ parent < 48 ∧ units + 1 ≤ sizeClass parent ∧ frameBound parent < frameBound sc ∧
      ∀ i (h : i < Reg.count), i ≠ 0 → i ≠ 1 → i ≠ 6 → i ≠ 7 → i ≠ 9 → i ≠ 16 → i ≠ 19 →
        v'[i] = v[i] := by
  let u := sizeClass sc * groupCount sc usage
  have hi : u < 128 := by dsimp [u]; omega
  obtain ⟨_, _, _, sizes⟩ := groupCount_facts sc usage hsc
  obtain ⟨classes, inc, fits, bound⟩ := sizes nested
  change parentClass u = 15 ∨ parentClass u = 19 ∨ parentClass u = 23 at classes
  have lo : 10 ≤ u := by
    apply Nat.le_of_not_gt
    intro h
    simp only [parentClass, ite_eq_left h] at classes
    omega
  obtain ⟨v₁, step₁, req, units, k₁⟩ := b98_step v m s u lo hi size
  obtain ⟨v₂, step₂, bit, n, k₂⟩ := b99_step v₁ m s u hi units
  have t₂ : word v₂ 8 = sizeClassesAddr := by
    unfold word at table ⊢
    rw [k₂ 8 (by decide) (by decide) (by decide) (by decide),
      k₁ 8 (by decide) (by decide) (by decide) (by decide) (by decide), table]
  obtain ⟨v₃, step₃, parent, k₃⟩ := b100_step v₂ m s u lo hi mem bit n t₂
  refine ⟨v₃, ?_, parent, ?_, inc, by omega, fits, bound, ?_⟩
  · exact ((ProvableZdr.Llama2c.StepsLe.blockAt (n := 10) func_alloc_slot step₁ (by decide)).trans
      (ProvableZdr.Llama2c.StepsLe.blockAt (n := 25) func_alloc_slot step₂ (by decide))).trans
      (ProvableZdr.Llama2c.StepsLe.blockAt (n := 25) func_alloc_slot step₃ (by decide))
  · unfold word at req ⊢
    rw [k₃ 6 (by decide) (by decide) (by decide) (by decide),
      k₂ 6 (by decide) (by decide) (by decide) (by decide), req]
  · intro i h n0 n1 n6 n7 n9 n16 n19
    rw [k₃ i h n0 n7 n9, k₂ i h n0 n1 n7, k₁ i h n6 n7 n16 n19]

/-- The caller saves the group count and parent class before pushing the return address. -/
noncomputable def nestedCallMem (v : Regs) (m : KernelData) : KernelData :=
  memStore (memStore (memStore m (word v 4 + 24) (word v 2)) (word v 4 + 16)
    (word v 7 |>.setWidth 32)) (word v 4 - 8) (0x4073cd : BitVec 64)

/-- The recursive call enters with the parent class in EDI and the request in RSI.
All registers except the stack pointer are unchanged. -/
theorem b101_call (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (wc : Writable image.code m (word v 4 + 24) 8) (wp : Writable image.code m (word v 4 + 16) 4)
    (wr : Writable image.code m (word v 4 - 8) 8) :
    ∃ a, (blk 101 Fn.alloc_slot.b101 v m s).blockStep image =
        .ofOption (Thread.enterFn image "alloc_slot" a (nestedCallMem v m)
          (.call "alloc_slot" 102 (some ⟨64, 0x4073cd⟩) :: s)) ∧
      word a 4 = word v 4 - 8 ∧ ∀ i (h : i < Reg.count), i ≠ 4 → a[i] = v[i] := by
  have pc : place_alloc_slot.pc Fn.alloc_slot.code 445 = 0x4073cd := by decide +kernel
  have wc' : Writable image.code m (Value.get 64 v[4] + 24) 8 := wc
  have wp' := wp.memStore (word v 4 + 24) (word v 2)
  have wr' := (wr.memStore (word v 4 + 24) (word v 2)).memStore (word v 4 + 16) ((word v 7).setWidth 32)
  simp only [word] at wp' wr'
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b101_eval]
  simp only [wc', wp', wr', pc, ↓reduceIte]
  refine ⟨_, rfl, rfl, ?_⟩
  alloc_slot_regs

end ProvableZdr.Mallocng.AllocSlot
