import ProvableZdr.Mallocng.AllocSlot.HalfPage
import ProvableZdr.Mallocng.AllocSlot.CountSelect
import ProvableZdr.Mallocng.AllocSlot.NestedClass

/-! The group-allocation branches after a successful meta return. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe)

/-- When the chosen group fits in half a page, the singleton test implements
`promote` and block 42 passes its exact byte size to the nested-class lookup. -/
theorem nested_size_counts (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (sc usage : Nat)
    (hs : sc < 48) (count : word v 3 = BitVec.ofNat 64 (tableCount sc usage))
    (stride : word v 13 = BitVec.ofNat 64 (16 * sizeClass sc))
    (nested : 16 * (sizeClass sc * groupCount sc usage) + 16 ≤ 2048) :
    ∃ w, StepsLe image 32 (blk 41 Fn.alloc_slot.b41 v m s) (blk 98 Fn.alloc_slot.b98 w m s) ∧
      word w 3 = BitVec.ofNat 64 (groupCount sc usage) ∧ word w 2 = BitVec.ofNat 64 (groupCount sc usage) ∧
      word w 9 = BitVec.ofNat 64 (16 * (sizeClass sc * groupCount sc usage)) ∧ NestedKeeps v w := by
  let raw := tableCount sc usage
  let n := groupCount sc usage
  have eq : promote sc raw = n := promote_tableCount sc usage
  obtain ⟨a, test, da, ba, ka⟩ := b41_count v m s raw (tableCount_bounds sc usage hs).2 count
  have ready : ∃ w, StepsLe image 24 (blk 41 Fn.alloc_slot.b41 v m s) (blk 42 Fn.alloc_slot.b42 w m s) ∧
      word w 2 = BitVec.ofNat 64 n ∧ word w 3 = BitVec.ofNat 64 n ∧ NestedKeeps v w := by
    by_cases one : raw = 1
    · have small : 16 * sizeClass sc + 16 ≤ 2048 := by
        by_cases fits : 16 * sizeClass sc + 16 ≤ 2048
        · exact fits
        have one' : n = 1 := by simpa only [promote, one, fits, and_false, ite_false] using eq.symm
        change 16 * (sizeClass sc * n) + 16 ≤ 2048 at nested
        simpa only [one', Nat.mul_one] using nested
      have two : n = 2 := by simpa only [promote, one, small, true_and, ite_true] using eq.symm
      rw [ite_eq_left one] at test
      obtain ⟨b, promoteStep, kb⟩ := b47_promote a m s sc hs small
        ((ka.reg 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stride)
      obtain ⟨w, setTwo, d, b', kw⟩ := b48_two b m s
      rw [two]
      exact ⟨w, ((StepsLe.blockAt (n := 8) func_alloc_slot test (by decide)).trans
        (StepsLe.blockAt (n := 8) func_alloc_slot promoteStep (by decide))).trans
        (StepsLe.blockAt (n := 8) func_alloc_slot setTwo (by decide)), d, b', (ka.trans kb).trans kw⟩
    · have same : raw = n := by simpa only [promote, one, false_and, ite_false] using eq
      rw [ite_eq_right one] at test
      exact ⟨a, StepsLe.blockAt func_alloc_slot test (by decide), same ▸ da, same ▸ ba, ka⟩
  obtain ⟨u, path, du, bu, ku⟩ := ready
  obtain ⟨w, takeNested, size, bw, dw, kw⟩ := b42_nested_counts u m s sc n hs (groupCount_facts sc usage hs).2.1 nested
    ((ku.reg 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stride) du
  exact ⟨w, path.trans (StepsLe.blockAt (n := 8) func_alloc_slot takeNested (by decide)),
    bw.trans bu, dw.trans du, size, ku.trans kw⟩

/-- The nonnull meta branch reads the actual usage counter, runs either table-selection
path, promotes a singleton when required and computes the strictly larger recursive class
and exact request in the call registers. -/
theorem nested_group_counts {E H m} (v : Regs) (s : List (Frame KernelData)) (sc : Nat) (hs : sc < 48)
    (mem : HeapMem E m H) (ctx : word v 15 = ctxAddr) (cls : word v 12 = BitVec.ofNat 64 sc)
    (index : word v 14 = BitVec.ofNat 64 sc) (stride : word v 13 = BitVec.ofNat 64 (16 * sizeClass sc))
    (request : Readable m (word v 4 + 16) 8)
    (nested : 16 * (sizeClass sc * groupCount sc (memLoad m (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) 64).toNat) + 16 ≤ 2048) :
    let usage := (memLoad m (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) 64).toNat
    let units := sizeClass sc * groupCount sc usage
    let parent := parentClass units
    ∃ w, StepsLe image 772 (blk 133 Fn.alloc_slot.b133 v m s) (blk 101 Fn.alloc_slot.b101 w m s) ∧
      word w 7 = BitVec.ofNat 64 parent ∧ word w 6 = BitVec.ofNat 64 (16 * units + 12) ∧
      sc < parent ∧ parent < 48 ∧ units + 1 ≤ sizeClass parent ∧ frameBound parent < frameBound sc ∧
      word w 2 = BitVec.ofNat 64 (groupCount sc usage) ∧ word w 3 = BitVec.ofNat 64 (groupCount sc usage) ∧
      ∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 6 → i ≠ 7 → i ≠ 8 → i ≠ 9 →
        i ≠ 16 → i ≠ 19 → i ≠ 20 → i ≠ 21 → w[i] = v[i] := by
  obtain ⟨a, selected, cs⟩ := count_path v s sc hs mem ctx cls index stride request
  have stride' : word a 13 = word v 13 := congrArg (Value.get 64) (cs.kept 13 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨b, sized, b3, b2, size, kb⟩ := nested_size_counts a m s sc _ hs (by rw [cs.count, cs.usage])
    (stride'.trans stride) nested
  have table := (kb.reg 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans cs.classes
  obtain ⟨w, lookup, dest, arg, inc, valid, fits, rank, kw⟩ := nested_class_path b m s sc _ hs mem table size nested
  have wordEq (j : Nat) (hj : j<Reg.count := by decide) (n0 : j≠0 := by decide) (n1 : j≠1 := by decide)
      (n6 : j≠6 := by decide) (n7 : j≠7 := by decide) (n9 : j≠9 := by decide)
      (cf : j≠16 := by decide) (zf : j≠19 := by decide) : word w j hj=word b j hj :=
    congrArg (Value.get 64) (kw j hj n0 n1 n6 n7 n9 cf zf)
  refine ⟨w, (selected.trans sized).trans lookup, dest, arg, inc, valid, fits, rank,
    (wordEq 2).trans b2,(wordEq 3).trans b3,?_⟩
  intro i hi n0 n1 n2 n3 n6 n7 n8 n9 n16 n19 n20 n21
  exact (kw i hi n0 n1 n6 n7 n9 n16 n19).trans ((kb i hi n0 n2 n3 n9 n16 n19).trans
    (cs.kept i hi n0 n1 n2 n3 n7 n8 n16 n19 n20 n21))

theorem nested_size_path (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (sc usage : Nat)
    (hs : sc < 48) (count : word v 3 = BitVec.ofNat 64 (tableCount sc usage))
    (stride : word v 13 = BitVec.ofNat 64 (16 * sizeClass sc))
    (nested : 16 * (sizeClass sc * groupCount sc usage) + 16 ≤ 2048) :
    ∃ w, StepsLe image 32 (blk 41 Fn.alloc_slot.b41 v m s) (blk 98 Fn.alloc_slot.b98 w m s) ∧
      word w 3 = BitVec.ofNat 64 (groupCount sc usage) ∧
      word w 9 = BitVec.ofNat 64 (16 * (sizeClass sc * groupCount sc usage)) ∧ NestedKeeps v w := by
  obtain ⟨w,run,b,_,size,keep⟩ := nested_size_counts v m s sc usage hs count stride nested
  exact ⟨w,run,b,size,keep⟩

theorem nested_group_path {E H m} (v : Regs) (s : List (Frame KernelData)) (sc : Nat) (hs : sc < 48)
    (mem : HeapMem E m H) (ctx : word v 15 = ctxAddr) (cls : word v 12 = BitVec.ofNat 64 sc)
    (index : word v 14 = BitVec.ofNat 64 sc) (stride : word v 13 = BitVec.ofNat 64 (16 * sizeClass sc))
    (request : Readable m (word v 4 + 16) 8)
    (nested : 16 * (sizeClass sc * groupCount sc (memLoad m (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) 64).toNat) + 16 ≤ 2048) :
    let usage := (memLoad m (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) 64).toNat
    let units := sizeClass sc * groupCount sc usage
    let parent := parentClass units
    ∃ w, StepsLe image 772 (blk 133 Fn.alloc_slot.b133 v m s) (blk 101 Fn.alloc_slot.b101 w m s) ∧
      word w 7 = BitVec.ofNat 64 parent ∧ word w 6 = BitVec.ofNat 64 (16 * units + 12) ∧
      sc < parent ∧ parent < 48 ∧ units + 1 ≤ sizeClass parent ∧ frameBound parent < frameBound sc ∧
      ∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 6 → i ≠ 7 → i ≠ 8 → i ≠ 9 →
        i ≠ 16 → i ≠ 19 → i ≠ 20 → i ≠ 21 → w[i] = v[i] := by
  obtain ⟨w,run,parent,arg,inc,valid,fit,rank,_,_,keep⟩ :=
    nested_group_counts v s sc hs mem ctx cls index stride request nested
  exact ⟨w,run,parent,arg,inc,valid,fit,rank,keep⟩

/-- From the successful meta return to the mapping policy. Block 44 receives the actual
chosen count, four times that count, the slot-byte product, the usage and the saved
request. The subsequent policy may reduce the count before calling `__mmap`. -/
theorem mapped_group_path {E H m} (v : Regs) (s : List (Frame KernelData)) (sc : Nat) (hs : sc < 48)
    (mem : HeapMem E m H) (ctx : word v 15 = ctxAddr) (cls : word v 12 = BitVec.ofNat 64 sc)
    (index : word v 14 = BitVec.ofNat 64 sc) (stride : word v 13 = BitVec.ofNat 64 (16 * sizeClass sc))
    (request : Readable m (word v 4 + 16) 8)
    (mapped : 2048 < 16 * (sizeClass sc * groupCount sc (memLoad m (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) 64).toNat) + 16) :
    let usage := memLoad m (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) 64
    let n := groupCount sc usage.toNat
    ∃ w, StepsLe image 720 (blk 133 Fn.alloc_slot.b133 v m s) (blk 44 Fn.alloc_slot.b44 w m s) ∧
      word w 1 = usage ∧ word w 7 = memLoad m (word v 4 + 16) 64 ∧ word w 3 = BitVec.ofNat 64 n ∧
      word w 8 = BitVec.ofNat 64 (4 * n) ∧ word w 9 = BitVec.ofNat 64 (16 * (sizeClass sc * n)) ∧
      ∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 7 → i ≠ 8 → i ≠ 9 →
        i ≠ 16 → i ≠ 19 → i ≠ 20 → i ≠ 21 → w[i] = v[i] := by
  let usage := memLoad m (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) 64
  obtain ⟨a, selected, cs⟩ := count_path v s sc hs mem ctx cls index stride request
  have stride' : word a 13 = word v 13 := congrArg (Value.get 64) (cs.kept 13 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨w, sized, bw, times, bytes, kw⟩ := mapped_size_path a m s sc (tableCount sc usage.toNat) hs
    (tableCount_bounds sc usage.toNat hs).2 (by rw [cs.count, cs.usage]) (stride'.trans stride)
    (groupCount sc usage.toNat) (promote_tableCount sc usage.toNat).symm mapped
  have keep (i : Nat) (hi : i < Reg.count) (h0 : i ≠ 0) (h2 : i ≠ 2) (h3 : i ≠ 3)
      (h8 : i ≠ 8) (h9 : i ≠ 9) (h16 : i ≠ 16) (h19 : i ≠ 19) : word w i hi = word a i hi :=
    congrArg (Value.get 64) (kw i hi h0 h2 h3 h8 h9 h16 h19)
  refine ⟨w, selected.trans sized, ?_, ?_, bw, times, bytes, ?_⟩
  · exact (keep 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans cs.usage
  · exact (keep 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans cs.request
  · intro i hi n0 n1 n2 n3 n7 n8 n9 n16 n19 n20 n21
    exact (kw i hi n0 n2 n3 n8 n9 n16 n19).trans (cs.kept i hi n0 n1 n2 n3 n7 n8 n16 n19 n20 n21)

end ProvableZdr.Mallocng.AllocSlot
