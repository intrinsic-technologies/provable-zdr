import ProvableZdr.Mallocng.AllocSlot.Common
import ProvableZdr.Mallocng.AllocSlot.GroupSize
import ProvableZdr.Llama2c.Img.Evals176
import X86Proofs.Refine.Lemma.Norm

/-! The singleton group's page-boundary loop at blocks 26 and 27. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs StepsLe word)

/-- Class zero selects a nested 496-byte group for every usage. -/
theorem classZeroCount (usage : Nat) : groupCount 0 usage = 30 := by
  by_cases h : 120 ≤ usage <;> simp [groupCount, smallCnt, h]

/-- At stride 16 the generated page-boundary test keeps taking its back edge.
The allocator creates class zero groups fully active, so they skip this loop. -/
theorem expansion_class_zero (span : BitVec 32) (aligned : span.toNat % 16 = 0) :
    (((span + 16) - 1) ^^^ span) = 15 ∧ (span + 16).toNat % 16 = 0 := by
  let high := BitVec.ofNat 28 (span.toNat / 16)
  have bound : span.toNat < 4294967296 := span.isLt
  have hh : high.toNat = span.toNat / 16 := Nat.mod_eq_of_lt (by omega)
  have h0 : span = high ++ (0 : BitVec 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_append_eq_mul_add, hh]
    change span.toNat = span.toNat / 16 * 16 + 0
    omega
  have h15 : span + 16 - 1 = high ++ (15 : BitVec 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_append_eq_mul_add, hh, BitVec.toNat_sub, BitVec.toNat_add]
    change ((4294967295 + (span.toNat + 16) % 4294967296) % 4294967296) = span.toNat / 16 * 16 + 15
    omega
  constructor
  · rw [h15, h0, BitVec.xor_append]
    simp
  · rw [BitVec.toNat_add]
    change ((span.toNat + 16) % 4294967296) % 16 = 0
    omega

def expansionSpan (sc n : Nat) : BitVec 32 := BitVec.ofNat 32 (16 + (16 * sizeClass sc) * n)

def expansionStride (sc : Nat) : BitVec 32 := BitVec.ofNat 32 (16 * sizeClass sc)

private def expandTest (span stride : BitVec 32) : Bool := ((stride + span - 1) ^^^ span).sle 4095

def expansionContinues (sc n : Nat) : Bool := expandTest (expansionSpan sc n) (expansionStride sc)

private theorem span_next (sc n : Nat) : expansionStride sc + expansionSpan sc n = expansionSpan sc (n + 1) := by
  simp only [expansionSpan, expansionStride, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
  congr 1
  omega

/-- A nonzero class reaches the next boundary within 168 back edges. -/

theorem partialExpansionBound : ∀ sc, sc < 48 → 0 < sc → ∀ a, a < 31 →
    ((List.range 169).any fun i => !(expansionContinues sc (a + 2 + i))) = true := by decide +kernel

abbrev low32 (v : Regs) (i : Fin Reg.count) := (word v i i.isLt).setWidth 32

private theorem lowPred (v : BitVec 32) :
    ((v.setWidth 64) - 1).setWidth 32 = v - 1 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
  change ((18446744073709551615 + v.toNat % 18446744073709551616) % 18446744073709551616) % 4294967296 = (4294967295 + v.toNat) % 4294967296
  have := v.isLt
  omega

private theorem cmpTest (x y : BitVec 64) :
    let z := (((x + y).setWidth 32).setWidth 64 - 1).setWidth 32 ^^^ y.setWidth 32
    ((cmpSpec z 4095).ZF || ((cmpSpec z 4095).SF != (cmpSpec z 4095).OF)) =
      expandTest (y.setWidth 32) (x.setWidth 32) := by
  dsimp only
  rw [Refine.cmpSpec_lt, cmpSpec_ZF, Refine.beq_or_toInt_lt, lowPred,
    BitVec.setWidth_add _ _ (by decide)]
  exact BitVec.sle_eq_decide.symm

/-- The expansion loop only changes RAX, RCX, RDX, RSI and comparison flags. -/
def ExpansionKeeps (v w : Regs) : Prop :=
  ∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 19 →
    i ≠ 20 → i ≠ 21 → w[i] = v[i]

private theorem ExpansionKeeps.trans {u v w : Regs} (a : ExpansionKeeps u v)
    (b : ExpansionKeeps v w) : ExpansionKeeps u w :=
  fun i hi h0 h1 h2 h6 h19 h20 h21 =>
    (b i hi h0 h1 h2 h6 h19 h20 h21).trans (a i hi h0 h1 h2 h6 h19 h20 h21)

private theorem ExpansionKeeps.stride {v w : Regs} (kept : ExpansionKeeps v w) :
    low32 w 9 = low32 v 9 :=
  congrArg (fun x => (Value.get 64 x).setWidth 32)
    (kept 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

private theorem b27_expand (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (blk 27 Fn.alloc_slot.b27 v m s).blockStep image = .next
        (if expandTest (low32 v 2) (low32 v 9) then blk 26 Fn.alloc_slot.b26 w m s
         else blk 28 Fn.alloc_slot.b28 w m s) ∧
      low32 w 1 = low32 v 9 + low32 v 2 ∧ low32 w 6 = low32 v 6 ∧ ExpansionKeeps v w := by
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b27_eval, cmpTest]
  change ∃ w, Thread.transfer image "alloc_slot" 27 s
    (if expandTest (low32 v 2) (low32 v 9) then _ else _) = .next
    (if expandTest (low32 v 2) (low32 v 9) then blk 26 Fn.alloc_slot.b26 w m s else blk 28 Fn.alloc_slot.b28 w m s) ∧ _
  split <;> rename_i branch
  all_goals
    try simp only [branch, ↓reduceIte]
    refine ⟨?_, ?step, ?sum, ?same, ?keep⟩
    case step => alloc_slot_jump
    case same => rfl
    case sum =>
      change (((((word v 9 + word v 2).setWidth 32).setWidth 64)).setWidth 32) = _
      simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
      exact BitVec.setWidth_add _ _ (by decide)
    case keep => alloc_slot_regs

private theorem b26_expand (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (blk 26 Fn.alloc_slot.b26 v m s).blockStep image = .next (blk 27 Fn.alloc_slot.b27 w m s) ∧
      low32 w 2 = low32 v 1 ∧ low32 w 6 = low32 v 6 + 1 ∧ ExpansionKeeps v w := by
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b26_eval]
  refine ⟨?_, ?step, ?span, ?count, ?keep⟩
  case step => alloc_slot_jump
  case span =>
    change (((low32 v 1).setWidth 64).setWidth 32) = _
    simp
  case count =>
    change (((low32 v 6 + 1).setWidth 64).setWidth 32) = _
    simp
  case keep => alloc_slot_regs

private theorem loop_to_exit (sc fuel n : Nat) (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (stop : expansionContinues sc (n + fuel) = false) (span : low32 v 2 = expansionSpan sc n)
    (count : low32 v 6 = BitVec.ofNat 32 n) (stride : low32 v 9 = expansionStride sc) :
    ∃ w j, j ≤ fuel ∧ StepsLe image (24 * (fuel + 1)) (blk 27 Fn.alloc_slot.b27 v m s)
      (blk 28 Fn.alloc_slot.b28 w m s) ∧ low32 w 6 = BitVec.ofNat 32 (n + j) ∧
      expansionContinues sc (n + j) = false ∧ ExpansionKeeps v w := by
  obtain ⟨a, test, nextSpan, sameCount, kept⟩ := b27_expand v m s
  rw [span, stride] at test
  change (blk 27 Fn.alloc_slot.b27 v m s).blockStep image = Thread.Outcome.next (if expansionContinues sc n then blk 26 Fn.alloc_slot.b26 a m s
    else blk 28 Fn.alloc_slot.b28 a m s) at test
  by_cases more : expansionContinues sc n = true
  · rw [ite_eq_left more] at test
    have pos : 0 < fuel := by
      cases fuel with
      | zero => simp [more] at stop
      | succ => omega
    have finish : n + 1 + (fuel - 1) = n + fuel := by omega
    obtain ⟨b, inc, sb, cb, kb⟩ := b26_expand a m s
    have one : low32 b 6 = BitVec.ofNat 32 (n + 1) := by
      rw [cb, sameCount, count, BitVec.ofNat_add]
      rfl
    obtain ⟨w, j, maxJ, tail, cw, crossed, after⟩ := loop_to_exit sc (fuel - 1) (n + 1) b m s
      (finish ▸ stop) (by rw [sb, nextSpan, stride, span, span_next]) one
      ((kb.stride.trans kept.stride).trans stride)
    have sum : n + (j + 1) = n + 1 + j := by omega
    exact ⟨w, j + 1, by omega, (((StepsLe.blockAt (n := 16) func_alloc_slot test (by decide)).trans
      (StepsLe.blockAt (n := 8) func_alloc_slot inc (by decide))).trans tail).mono (by omega),
      sum ▸ cw, sum ▸ crossed, (kept.trans kb).trans after⟩
  · rw [ite_eq_right more] at test
    exact ⟨a, 0, Nat.zero_le _, (StepsLe.blockAt (n := 16) func_alloc_slot test (by decide)).mono (by omega),
      sameCount.trans count, by simpa using Bool.eq_false_iff.mpr more, kept⟩
termination_by fuel

/-- A partially active singleton group reaches the clamp and `active_idx` store at block 28.
The initial registers are those produced by block 25. RSI contains the count at the first
page boundary, before clamping it to the number of slots. -/
theorem expansion_run {g : Meta} (masks : g.MasksOk) (cls : g.sc < 48) (last : g.lastIdx < 32)
    (incomplete : g.activeIdx < g.lastIdx) (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (span : low32 v 2 = expansionSpan g.sc (g.activeIdx + 2))
    (count : low32 v 6 = BitVec.ofNat 32 (g.activeIdx + 2)) (stride : low32 v 9 = expansionStride g.sc) :
    ∃ w j, j ≤ 168 ∧ StepsLe image 4056 (blk 27 Fn.alloc_slot.b27 v m s)
      (blk 28 Fn.alloc_slot.b28 w m s) ∧ low32 w 6 = BitVec.ofNat 32 (g.activeIdx + 2 + j) ∧
      expansionContinues g.sc (g.activeIdx + 2 + j) = false ∧ ExpansionKeeps v w := by
  have pos : 0 < g.sc := by
    by_cases z : g.sc = 0
    · have := masks.classZeroFull z; omega
    · omega
  have bound := partialExpansionBound g.sc cls pos g.activeIdx (by omega)
  obtain ⟨i, hi, cross⟩ := List.any_eq_true.mp bound
  have small := List.mem_range.mp hi
  have stop : expansionContinues g.sc (g.activeIdx + 2 + i) = false := by simpa using cross
  obtain ⟨w, j, hj, run, cw, crossed, kept⟩ := loop_to_exit g.sc i _ v m s stop span count stride
  exact ⟨w, j, by omega, run.mono (by omega), cw, crossed, kept⟩

end ProvableZdr.Mallocng.AllocSlot
