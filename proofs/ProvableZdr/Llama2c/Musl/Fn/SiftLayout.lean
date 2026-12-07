import ProvableZdr.Llama2c.Musl.Fn.SiftCompare
import ProvableZdr.Llama2c.Musl.Fn.SiftGates
import ProvableZdr.Llama2c.Musl.Fn.SortTree

namespace ProvableZdr.Llama2c.Sift
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

/-- Mutable words while sift searches for the rotation path. -/
inductive Scratch where
  | pc | path (i : Fin 22)
  deriving DecidableEq

structure Table where
  root : Tree
  base : BitVec 64
  sp : BitVec 64
  lp : BitVec 64
  words : Nat → List UInt8

def Table.scratch (t : Table) : Scratch → BitVec 64
  | .pc => t.sp-8
  | .path i => t.sp+48 + (BitVec.ofNat 64 i.val <<< 3)

structure ProtectedWord (t : Table) (m : KernelData) (a val : BitVec 64) : Prop where
  read : Readable m a 8
  value : memLoad m a 64 = val
  apart : ∀ s, Apart m a 8 (t.scratch s) 8

theorem ProtectedWord.kept {t m m' a val s} (w : ProtectedWord t m a val)
    (change : KeptBytes m m' [(t.scratch s,8)]) : ProtectedWord t m' a val :=
  ⟨change.readable w.read, (change.load (n := 64) w.read.1
    (by simpa only [List.mem_singleton, forall_eq] using w.apart s)).trans w.value,
    fun j => Apart.of_space' change.space (w.apart j)⟩

/-- Fixed locals and the TokenIndex records and strings used by the comparisons. All
bounds and separation conditions refer to actual machine addresses. -/
structure Layout (t : Table) (m : KernelData) : Prop where
  rank : t.root.rank ≤ 21
  context : ProtectedWord t m (t.sp+8) 0x401560
  rootPtr : ProtectedWord t m (t.sp+16) (cell t.base t.root.root)
  ar : ProtectedWord t m (t.sp+24) (t.sp+48)
  lp : ProtectedWord t m (t.sp+32) t.lp
  width : ProtectedWord t m (t.sp+40) 16
  leonardo : ∀ r, r ≤ 21 → ProtectedWord t m (t.lp + BitVec.ofNat 64 (8*r)) (BitVec.ofNat 64 (16*size r))
  read : ∀ s, Readable m (t.scratch s) 8
  write : ∀ s, Writable code m (t.scratch s) 8
  apart : ∀ i j, i ≠ j → Apart m (t.scratch i) 8 (t.scratch j) 8
  operand : ∀ i, t.root.start ≤ i → i < t.root.endIdx → Bsearch.Operand m (cell t.base i) (t.words i)
  separated : ∀ i, t.root.start ≤ i → i < t.root.endIdx → ∀ s,
    Bsearch.separated m (cell t.base i) (t.words i) (t.scratch s,8)

theorem Layout.kept {t m m' s} (layout : Layout t m) (k : KeptBytes m m' [(t.scratch s,8)]) :
    Layout t m' := by
  refine ⟨layout.rank, layout.context.kept k, layout.rootPtr.kept k, layout.ar.kept k,
    layout.lp.kept k, layout.width.kept k, fun r hr => (layout.leonardo r hr).kept k,
    fun j => k.readable (layout.read j), fun j => k.writable (layout.write j),
    fun i j neq => Apart.of_space' k.space (layout.apart i j neq), ?_, ?_⟩
  · intro i lo hi
    exact (layout.operand i lo hi).kept k
      (by simpa only [List.mem_singleton, forall_eq] using layout.separated i lo hi s)
  · intro i lo hi j
    obtain ⟨a, b⟩ := layout.separated i lo hi j
    have ptr := k.load (n := 64) (layout.operand i lo hi).ptr.1
      (by simpa only [List.mem_singleton, forall_eq] using (layout.separated i lo hi s).1)
    exact ⟨Apart.of_space' k.space a, by rw [ptr]; exact Apart.of_space' k.space b⟩

/-- The live registers at the signed order test. EBX contains the order and RBP the
number of pointers already saved, including the starting root. -/
structure AtGuard (t : Table) (u : Tree) (count : Nat) (v : Regs) : Prop where
  rank : (word v 3).setWidth 32 = BitVec.ofNat 32 u.rank
  countReg : word v 5 = BitVec.ofNat 64 count
  sp : word v 4 = t.sp
  head : word v 14 = cell t.base u.root
  cmp : word v 13 = 0x40c08c
  stride : word v 15 = -16

theorem AtGuard.kept {t u count v w} (regs : AtGuard t u count v) (k : Keep v w) :
    AtGuard t u count w := by
  obtain ⟨r3,r4,r5,_,r13,r14,r15,_⟩ := k
  constructor <;> simp only [word, r3, r4, r5, r13, r14, r15] <;>
    first | exact regs.rank | exact regs.countReg | exact regs.sp | exact regs.head | exact regs.cmp | exact regs.stride

theorem AtGuard.test {t u count v} (regs : AtGuard t u count v) (small : u.rank ≤ 21) :
    ((word v 3).setWidth 32).toInt = u.rank := by
  rw [regs.rank, BitVec.toInt_eq_toNat_of_lt]
  · simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show u.rank < 2^32 by omega)]
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem lp_index (rank : Nat) (branch : 2 ≤ rank) (small : rank ≤ 21) (lp : BitVec 64) :
    lp + (((BitVec.ofNat 32 rank).signExtend 64) <<< 3) - 16 =
      lp + BitVec.ofNat 64 (8*(rank-2)) := by
  have rn : (BitVec.ofNat 32 rank).toNat = rank := by simp [Nat.mod_eq_of_lt (show rank < 2^32 by omega)]
  have msb : (BitVec.ofNat 32 rank).msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by rw [rn]; omega)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false msb]
  have cast : (BitVec.ofNat 32 rank).setWidth 64 = BitVec.ofNat 64 rank := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, rn]
  rw [cast]
  have eq : 8*rank = 8*(rank-2) + 16 := by omega
  have scaled := congrArg (BitVec.ofNat 64) eq
  rw [BitVec.ofNat_mul, BitVec.ofNat_add] at scaled
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change lp + (BitVec.ofNat 64 rank * 8) - 16 = _
  change (8 : BitVec 64) * BitVec.ofNat 64 rank = BitVec.ofNat 64 (8*(rank-2)) + 16 at scaled
  rw [BitVec.mul_comm, scaled]
  bv_omega

/-- The first probe loads the order-minus-two Leonardo word and passes the original
root and the left child; R12 and R14 now hold the two subtree roots. -/
theorem firstOperands {t u count v m} (regs : AtGuard t u count v) (layout : Layout t m)
    (branch : 2 ≤ u.rank) (small : u.rank ≤ 21) :
    ComparisonSite.rootLeft.reads v m ∧
      ComparisonSite.rootLeft.arguments v m = (cell t.base t.root.root, cell t.base u.left.root) ∧
      ComparisonSite.rightChild v .rootLeft = cell t.base u.right.root ∧
      ComparisonSite.leftChild v m .rootLeft = cell t.base u.left.root := by
  have addr : ComparisonSite.leonardoAddr v m = t.lp + BitVec.ofNat 64 (8*(u.rank-2)) := by
    unfold ComparisonSite.leonardoAddr
    rw [regs.sp, regs.rank, layout.lp.value, lp_index u.rank branch small]
  have leo := layout.leonardo (u.rank-2) (by omega)
  have ⟨rt, lf⟩ := u.addresses branch t.base
  have left : ComparisonSite.leftChild v m .rootLeft = cell t.base u.left.root := by
    simp only [ComparisonSite.leftChild, regs.head, regs.stride, addr, leo.value]
    exact lf
  refine ⟨⟨regs.sp ▸ layout.lp.read, regs.sp ▸ layout.rootPtr.read, addr ▸ leo.read⟩, ?_, ?_, left⟩
  · change (memLoad m (word v 4+16) 64, ComparisonSite.leftChild v m .rootLeft) = _
    rw [regs.sp, layout.rootPtr.value, left]
  · simpa only [ComparisonSite.rightChild, regs.head, regs.stride] using rt

end ProvableZdr.Llama2c.Sift
